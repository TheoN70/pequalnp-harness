#!/usr/bin/env bash
# box_ok.sh <worktree> <id>: early-submit trigger (b) (the owner, 2026-12-01 « Oui, adopter (b) », CLAUDE.md ff4b3b9): a successful box
# compile of the byte-identical final file counts as the check. Tidies the step file first (tools/pnp.sh tidy, as early_submit.sh --send
# does, so the bytes compiled are the bytes sent), copies it into .pnp/ (rcompile's .rlog must not land beside the step file: --send
# refuses any other changed file), compiles that copy on the box (rcompile.sh -m BOX_OK_M -t BOX_OK_T), and on rc 0 with 0 errors writes
# its sha256 to .pnp/<id>.boxok and prints "BOX-OK <sha256> peak_kb=<n>". early_submit.sh --send then refuses a file whose sha differs.
# Exit 0 BOX-OK, 1 compile failed or errors, 2 box down / no result (no early submit: the normal path runs).
#   box_ok.sh --demo   fake pnp.sh and rcompile.sh: ok, a failed compile, a box down
set -u
T=$(dirname "$(readlink -f "$0")")
RC=${BOX_OK_RCOMPILE:-$T/rcompile.sh}
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; ok=1
  mkdir -p "$d/wt/.pnp" "$d/wt/tools" "$d/wt/lean/X"; echo '{"gap": {"file": "lean/X/V_a__k3.lean"}}' > "$d/wt/.pnp/L-1.json"
  printf 'theorem t : True := trivial -- c\n' > "$d/wt/lean/X/V_a__k3.lean"
  printf '#!/bin/sh\nsed -i "s/ -- c//" lean/X/V_a__k3.lean\n' > "$d/wt/tools/pnp.sh"; chmod +x "$d/wt/tools/pnp.sh"
  printf '#!/bin/sh\nfor f; do case $f in *.lean) echo "$(basename $f) rc=${FAKE_RC:-0} peak_kb=123 errors=${FAKE_ERR:-0}";; esac; done\n' > "$d/rc"; chmod +x "$d/rc"
  touch "$d/hold"; BOX_OK_HOLD=$d/hold PNP_BOX=x "$0" "$d/wt" L-1 >/dev/null 2>&1; [ $? = 2 ] || ok=0   # owner hold: normal path at once
  export BOX_OK_HOLD=$d/none
  out=$(BOX_OK_RCOMPILE=$d/rc PNP_BOX=x "$0" "$d/wt" L-1); [ $? = 0 ] && case $out in "BOX-OK "*" peak_kb=123") ;; *) ok=0;; esac
  [ "$(cat "$d/wt/.pnp/L-1.boxok")" = "$(sha256sum < "$d/wt/lean/X/V_a__k3.lean" | cut -d' ' -f1)" ] || ok=0   # the tidied bytes
  grep -q -- "-- c" "$d/wt/lean/X/V_a__k3.lean" && ok=0
  rm "$d/wt/.pnp/L-1.boxok"; FAKE_ERR=2 BOX_OK_RCOMPILE=$d/rc PNP_BOX=x "$0" "$d/wt" L-1 >/dev/null 2>&1; [ $? = 1 ] && [ ! -e "$d/wt/.pnp/L-1.boxok" ] || ok=0
  printf '#!/bin/sh\nexit 76\n' > "$d/rc"; BOX_OK_RCOMPILE=$d/rc PNP_BOX=x "$0" "$d/wt" L-1 >/dev/null 2>&1; [ $? = 2 ] || ok=0
  [ $ok = 1 ] && { echo "box_ok demo ok"; exit 0; }; echo "box_ok demo FAILED"; exit 1
fi
wt=${1:?worktree}; id=${2:?id}
file=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["gap"]["file"])' "$wt/.pnp/$id.json" 2>/dev/null) || { echo "box_ok: no state for $id" >&2; exit 2; }
[ -n "${PNP_BOX:-}" ] || PNP_BOX=$(cat "$T/../master/leases/box" 2>/dev/null); export PNP_BOX
[ -n "$PNP_BOX" ] || { echo "box_ok: no box" >&2; exit 2; }
[ -e "${BOX_OK_HOLD:-$T/../master/leases/box.owner-hold}" ] && { echo "box_ok: the owner holds the box stopped: normal path" >&2; exit 2; }
(cd "$wt" && tools/pnp.sh tidy "$id") >&2 || { echo "box_ok: tidy failed" >&2; exit 2; }
sha=$(sha256sum < "$wt/$file" | cut -d' ' -f1); cp "$wt/$file" "$wt/.pnp/$(basename "$file")"
r=$("$RC" -m "${BOX_OK_M:-16G}" -p 1 -t "${BOX_OK_T:-30m}" "$wt/.pnp/$(basename "$file")" 2>&1); rc=$?
rm -f "$wt/.pnp/$(basename "$file")" "$wt/.pnp/$(basename "$file").rlog"
[ $rc = 76 ] && { echo "box_ok: box unreachable" >&2; exit 2; }
line=$(echo "$r" | grep -E " rc=[0-9]+ peak_kb=[0-9]* errors=[0-9]+" | tail -1)
[ -n "$line" ] || { echo "box_ok: no compile result: ${r: -300}" >&2; exit 2; }
case $line in *" rc=0 "*" errors=0"*) ;; *) echo "box_ok: compile failed: $line" >&2; exit 1;; esac
[ "$(sha256sum < "$wt/$file" | cut -d' ' -f1)" = "$sha" ] || { echo "box_ok: the step file changed during the compile" >&2; exit 1; }
echo "$sha" > "$wt/.pnp/$id.boxok"
echo "BOX-OK $sha peak_kb=$(echo "$line" | grep -oP "peak_kb=\K[0-9]*")"
