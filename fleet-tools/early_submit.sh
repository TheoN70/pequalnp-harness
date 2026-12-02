#!/usr/bin/env bash
# early_submit.sh: submit before the local Lean compile (the owner, 2026-12-01 ~19:15 UTC, CLAUDE.md Conventions): only for a file whose
# every `decide +kernel` fact a native port re-checked (the generator printed NATIVE-OK), with Master's lease, run by autosolve.sh
# (EARLY_SUBMIT routes). The lease is KEPT: the caller compiles in parallel and then runs `early_submit.sh --done` (release submitted)
# or `--fail` (close the PR at once, release out_of_time, verdict line, EARLY-FAIL in events.log).
#   early_submit.sh --send <worktree> <id> <lease.json>   PR opened: prints "PR <n>" (exit 0); refused before any push: exit 1;
#                                                          lease withdrawn: exit 3 (nothing sent)
#   early_submit.sh --done <id> <lease.json> <pr>         release submitted (the compile passed)
#   early_submit.sh --fail <id> <lease.json> <pr> [slot] [route]  close the PR, release out_of_time, verdict line, EARLY-FAIL logged
#   early_submit.sh --demo                                 fake git / gh / curl: the guards, the send, the fail path
# The same guards as tools/pnp.sh submit except "the file that was checked": 1..524288 bytes, no sorry, comments removed
# (pnp.sh tidy), the step still open, exactly one added file against upstream main, the file not on main, the lease beaten
# right before the PR (withdrawn: stop).
set -u
T=$(dirname "$(readlink -f "$0")"); P=$(dirname "$(dirname "$T")"); L=${EARLY_LEASES:-$P/master/leases}; V=${EARLY_VERDICTS:-$P/master/verdicts.txt}
DESK=${DESK:-https://pequalnp.com/desk}; UP=open-goat/pequalnp-proofs
lid() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$1" 2>/dev/null; }
field() { python3 -I -c 'import json,sys; g=json.load(open(sys.argv[1]))["gap"]; print(g.get(sys.argv[2]) or "")' "$1" "$2" 2>/dev/null; }
log() { echo "$(date -u +%H:%M:%S) $*" >> "$L/events.log"; }

send() { # <wt> <id> <lease.json>
  local wt=$1 id=$2 lease=$3 file lease_id b
  file=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["gap"]["file"])' "$wt/.pnp/$id.json" 2>/dev/null) || { echo "no state for $id in $wt" >&2; return 1; }
  lease_id=$(lid "$lease"); [[ "$lease_id" =~ ^[0-9a-f-]{36}$ ]] || { echo "no lease id: early submit needs Master's lease" >&2; return 1; }
  (cd "$wt" && tools/pnp.sh tidy "$id") >&2 || return 1
  b=$(wc -c < "$wt/$file"); [ "$b" -ge 1 ] && [ "$b" -le 524288 ] || { echo "refused: $file is $b bytes" >&2; return 1; }
  grep -q 'sorry' "$wt/$file" && { echo "refused: $file contains sorry" >&2; return 1; }
  # trigger (b): a box-compiled file (box_ok.sh wrote its sha256 after tidy) is sent only byte for byte
  [ -f "$wt/.pnp/$id.boxok" ] && [ "$(sha256sum < "$wt/$file" | cut -d' ' -f1)" != "$(cat "$wt/.pnp/$id.boxok")" ] && { echo "refused: $file is not the box-compiled bytes" >&2; return 1; }
  [ -z "$(git -C "$wt" status --porcelain | grep -v " $file\$" | grep -v '^?? \.pnp/')" ] || { echo "refused: other files changed" >&2; return 1; }
  st=$(curl -sG --max-time 15 "$DESK/step" --data-urlencode "gap=$id" | python3 -I -c 'import json,sys; print(json.load(sys.stdin).get("state",""))' 2>/dev/null)
  case $st in open|leased|"") ;; *) echo "refused: $id is $st" >&2; return 1;; esac
  git -C "$wt" checkout -q -b "$id" 2>/dev/null || git -C "$wt" checkout -q "$id" || return 1
  git -C "$wt" add "$file" && { git -C "$wt" diff --cached --quiet || git -C "$wt" commit -q -m "$id"; } || return 1
  git -C "$wt" fetch -q "https://github.com/$UP.git" main || return 1
  git -C "$wt" cat-file -e "FETCH_HEAD:$file" 2>/dev/null && { echo "refused: $file is already on main" >&2; return 1; }
  [ "$(git -C "$wt" diff --name-status "$(git -C "$wt" merge-base FETCH_HEAD HEAD)" HEAD)" = "A	$file" ] || { echo "refused: the PR would not add exactly $file" >&2; return 1; }
  git -C "$wt" push -q -u origin "$id" || return 1
  r=$(curl -sS --max-time 15 -X POST -w '\n%{http_code}' "$DESK/beat?lease=$lease_id" 2>/dev/null)
  echo "${r%$'\n'*}" | grep -q '"withdrawn": *true' && { echo "lease withdrawn: not sent" >&2; return 3; }
  pr=$(gh pr create --repo "$UP" --title "$id" --body "Lease: $lease_id" 2>&1 | grep -oE '/pull/[0-9]+' | tail -1 | cut -d/ -f3)
  [ -n "$pr" ] || { echo "gh pr create gave no PR number" >&2; return 1; }
  echo "PR $pr"; }

done_() { curl -sS --max-time 20 -o /dev/null -X POST "$DESK/release?lease=$(lid "$2")&reason=submitted"; echo "$1: PR #$3 kept, released submitted"; }

fail() { # <id> <lease.json> <pr> [slot]
  gh pr close "$3" --repo "$UP" >/dev/null 2>&1 || echo "gh pr close #$3 failed: close it by hand" >&2
  curl -sS --max-time 20 -o /dev/null -X POST "$DESK/release?lease=$(lid "$2")&reason=out_of_time"
  ( flock 7; grep -v "^$1 " "$V" > "$V.tmp" 2>/dev/null; echo "$1 out_of_time @$(date +%s)" >> "$V.tmp" && mv "$V.tmp" "$V" ) 7>"$V.lock"
  log "EARLY-FAIL ${4:-?} $1 PR #$3 route=${5:-?} closed (local compile failed after an early submit)"; echo "$1: PR #$3 closed, released out_of_time"; }

case "${1:-}" in
  --send) shift; send "$@"; exit $?;;
  --done) shift; done_ "$@";;
  --fail) shift; fail "$@";;
  --demo)
    SELF=$(readlink -f "$0"); d=$(mktemp -d); ok=1; mkdir -p "$d/bin" "$d/wt/.pnp" "$d/wt/tools" "$d/wt/lean/PEqualNP/Outside"
    cat > "$d/bin/gh" <<'G'
#!/bin/bash
echo "gh $*" >> "$DEMO_LOG"; case "$1 $2" in "pr create") echo "https://github.com/open-goat/pequalnp-proofs/pull/4242";; esac
G
    cat > "$d/bin/curl" <<'C'
#!/bin/bash
echo "curl $*" >> "$DEMO_LOG"; case "$*" in *"/step"*) echo '{"state":"leased"}';; *beat*) printf '{"ok":true}\n200';; esac
C
    cat > "$d/bin/git" <<'S'
#!/bin/bash
echo "git $*" >> "$DEMO_LOG"
case "$*" in *"status --porcelain"*) echo "?? lean/PEqualNP/Outside/L_meta_7.lean";; *"cat-file -e"*) exit 1;; *"merge-base"*) echo base;;
  *"diff --name-status"*) printf 'A\tlean/PEqualNP/Outside/L_meta_7.lean\n';; *"diff --cached --quiet"*) exit 1;; esac; exit 0
S
    printf '#!/bin/bash\nexit 0\n' > "$d/wt/tools/pnp.sh"; chmod +x "$d/bin/"* "$d/wt/tools/pnp.sh"
    echo '{"gap":{"id":"L-meta-7","file":"lean/PEqualNP/Outside/L_meta_7.lean"}}' > "$d/wt/.pnp/L-meta-7.json"
    echo '{"gap":{"id":"L-meta-7"},"lease":{"id":"00000000-0000-0000-0000-000000000007"}}' > "$d/lease.json"
    echo "theorem x : True := trivial" > "$d/wt/lean/PEqualNP/Outside/L_meta_7.lean"
    export DEMO_LOG=$d/log PATH="$d/bin:$PATH" EARLY_LEASES=$d EARLY_VERDICTS=$d/verdicts.txt; : > "$d/events.log"
    [ "$(bash "$SELF" --send "$d/wt" L-meta-7 "$d/lease.json")" = "PR 4242" ] || ok=0
    grep -q "git -C $d/wt push -q -u origin L-meta-7" "$d/log" && grep -q "gh pr create --repo open-goat/pequalnp-proofs --title L-meta-7 --body Lease: 00000000-0000-0000-0000-000000000007" "$d/log" || ok=0
    grep -q "release" "$d/log" && ok=0                                   # the lease is kept until the compile ends
    echo "sorry" >> "$d/wt/lean/PEqualNP/Outside/L_meta_7.lean"; : > "$d/log"
    bash "$SELF" --send "$d/wt" L-meta-7 "$d/lease.json" 2>/dev/null && ok=0; grep -q "push" "$d/log" && ok=0   # sorry: refused before any push
    echo '{"gap":{"id":"L-meta-7"},"lease":{"id":""}}' > "$d/nolease.json"; sed -i '$d' "$d/wt/lean/PEqualNP/Outside/L_meta_7.lean"
    bash "$SELF" --send "$d/wt" L-meta-7 "$d/nolease.json" 2>/dev/null && ok=0  # no lease: refused
    : > "$d/log"; bash "$SELF" --fail L-meta-7 "$d/lease.json" 4242 auto3 value6mig >/dev/null
    grep -q "gh pr close 4242" "$d/log" && grep -q "reason=out_of_time" "$d/log" && grep -q "EARLY-FAIL auto3 L-meta-7 PR #4242 route=value6mig" "$d/events.log" \
      && grep -qE "^L-meta-7 out_of_time @[0-9]+$" "$d/verdicts.txt" || ok=0
    : > "$d/log"; bash "$SELF" --done L-meta-7 "$d/lease.json" 4242 >/dev/null; grep -q "reason=submitted" "$d/log" || ok=0
    rm -rf "$d"; [ $ok = 1 ] && { echo "early_submit demo ok"; exit 0; }; echo "early_submit demo FAILED"; exit 1;;
  *) sed -n '2,13p' "$0" >&2; exit 2;;
esac
