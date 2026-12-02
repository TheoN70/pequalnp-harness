#!/usr/bin/env bash
# Run one heavy search on the remote box (address in gitignored master/leases/box or PNP_BOX), same absolute paths there.
#   rrun.sh [-m 6G] [-t 30m] -i in1,in2 -o out1,out2 -- <cmd> [args...]
# Inputs are copied to the same path on the box (a lease JSON loses its "lease" field: the box never holds desk access),
# outputs copied back; stdout/stderr and the exit code are the command's. fleet-tools is mirrored and built on the box
# (rrun.sh --sync). Box unreachable: exit 76, the caller runs locally. Remote time logged in master/leases/remote-hours.log.
set -u
T=$(dirname "$(readlink -f "$0")"); PENP=$(dirname "$(dirname "$T")"); L=$PENP/master/leases
box=${PNP_BOX:-$(cat "$L/box" 2>/dev/null)}; [ -n "$box" ] || exit 76; [ -e "$L/box.owner-hold" ] && exit 76   # the owner holds the box stopped (2026-12-02): local at once
S="ssh -o BatchMode=yes -o ConnectTimeout=10 -o ServerAliveInterval=30 -o ServerAliveCountMax=6 $box"   # a dead box ends a run within ~1 min
if [ "${1:-}" = --demo ]; then   # --here selection: small files yes, big file / lease JSON / .git no
  me=$(readlink -f "$0"); d=$(mktemp -d); cd "$d" && mkdir .git sub && echo x > run.py && echo y > sub/a.txt && echo '{"gap":1,"lease":{"id":"z"}}' > l.json && echo '{"gap":1}' > g.json
  head -c 60M /dev/zero > big.bin; got=$(PNP_BOX=demo "$me" --here -- --here-list | sort | tr '\n' ' ')
  cd /; rm -rf "$d"; [ "$got" = "g.json run.py sub/a.txt " ] && { echo "rrun demo ok"; exit 0; }; echo "rrun demo FAILED: $got"; exit 1; fi
down=$L/box.down
if [ "${1:-}" = --sweep ]; then   # box_auto, hourly: --here copies and rcompile scratch older than 24 h; never the clone, tools or venvs
  $S 'for d in $(cat /root/rrun-here.list 2>/dev/null | sort -u); do
      case "$d/" in /|/root/|/home/|"'"$T"'"/*|"'"$PENP"'"/|"'"$PENP"'"/harness/*|"'"$PENP"'"/fleet-tools/*|"'"$PENP"'"/master/*|*/pequalnp-proofs/*|/root/pequalnp-proofs/*|/root/.elan/*|*sat-venv*|*cirbo*) continue;; esac
      case "'"$T"'/" in "$d"/*) continue;; esac   # an ancestor of the tools: never
      [ -d "$d" ] && [ -z "$(find "$d" -newermt "-24 hours" -print -quit)" ] && rm -rf "$d" && echo "swept $d"; done
    [ -d /root/jobs ] && find /root/jobs -mindepth 1 -maxdepth 1 -mmin +1440 -exec rm -rf {} + ; df -BG --output=avail / | tail -1'; exit; fi
if [ "${1:-}" = --sync ]; then   # tools only: never master/ (leases)
  rsync -a --delete --exclude sat-venv --exclude __pycache__ -e "ssh -o BatchMode=yes" "$T/" "$box:$T/" && $S "ln -sfn harness/fleet-tools $PENP/fleet-tools; ln -sfn harness/master $PENP/master; cd $T && make -s >/dev/null && { [ -x sat-venv/bin/python ] || { python3 -m venv sat-venv && sat-venv/bin/pip -q install -r requirements.txt; }; }"; exit; fi
mem=6G tmo=30m ins= outs=
here=; while [ $# -gt 0 ] && [ "$1" != -- ]; do case $1 in --here) here=1; shift; continue;; -m) mem=$2;; -t) tmo=$2;; -i) ins=$2;; -o) outs=$2;; esac; shift 2; done; shift
# --here (Orchestrator 2026-11-29): the current dir's files < 50 MB go up, everything comes back (new files too). Lease JSONs
# (a "lease" key) and anything under master/ never leave this machine. ponytail: the copy stays on the box (scratch).
herelist() { case $PWD/ in "$PENP"/master/*|"$(readlink -f "$PENP/master")"/*) echo "rrun --here: not from master/" >&2; return 1;; esac
  find . -type f -size -50M ! -path "./.git/*" ! -name "*.lock" | while read -r f; do
    case $f in *.json) python3 -I -c 'import json,sys; sys.exit(0 if "lease" in json.load(open(sys.argv[1])) else 1)' "$f" 2>/dev/null && continue;; esac; echo "${f#./}"; done; }
[ "${1:-}" = --here-list ] && { herelist; exit; }   # what --here would send (self-check)
[ -n "$(find "$down" -mmin -5 2>/dev/null)" ] && exit 76   # box seen down < 5 min ago: local at once
# down = 2 failed probes in a row within 2 min (Orchestrator 2026-11-28: one slow probe on a busy box sent everything local)
if fr=$($S "df -BG --output=avail / | tail -1 | tr -dc 0-9" 2>/dev/null); then rm -f "$L/box.fail1"; echo "$fr" > "$L/box.free"
  # box disk (Orchestrator 2026-11-29, after the local disk-full night): under 10 GB free the caller runs locally
  [ "${fr:-0}" -ge "${BOX_DISK_MIN_G:-10}" ] || { echo "$(date -u +%FT%TZ) rrun refused: box has ${fr}G free" >> "$L/box-disk-low.log"; exit 76; }
else
  [ -n "$(find "$L/box.fail1" -mmin -2 2>/dev/null)" ] && touch "$down" || touch "$L/box.fail1"; exit 76; fi
# at most RRUN_MAX (36; 20 on the 16-core box until 2026-11-29) jobs on the box at once, all in pnpbox.slice (BOX_MAX 115G of 125); a job waits up to 2 min for a slot, then the caller runs it locally
slot=; for w in $(seq 0 24); do for i in $(seq 1 "${RRUN_MAX:-36}"); do exec 6>"$L/boxjob.$i"; flock -n 6 && { slot=$i; break 2; }; done; sleep 5; done
[ -n "$slot" ] || exit 76
[ -n "${RRUN_NOSYNC:-}" ] || flock "$L/box-sync.lock" "$0" --sync >/dev/null 2>&1   # incremental: other sessions edit fleet-tools, the box must never run a stale copy
t0=$(date +%s); tmp=$(mktemp -d)
if [ -n "$here" ]; then lst=$tmp/here.lst; herelist > "$lst" || exit 1
  $S "mkdir -p '$PWD' && echo '$PWD' >> /root/rrun-here.list" && rsync -a --files-from="$lst" -e "ssh -o BatchMode=yes" ./ "$box:$PWD/" || exit 76; fi
for f in ${ins//,/ }; do
  src=$f; if python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if "lease" in d else 1)' "$f" 2>/dev/null; then
    src=$tmp/$(basename "$f"); python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); d.pop("lease"); json.dump(d, open(sys.argv[2], "w"))' "$f" "$src"; fi
  $S "mkdir -p '$(dirname "$f")'" && scp -q -o BatchMode=yes "$src" "$box:$f" || exit 76; done
for f in ${outs//,/ }; do $S "mkdir -p '$(dirname "$f")'"; done
q=; for a in "$@"; do q="$q '${a//\'/\'\\\'\'}'"; done
$S "cd '$PWD' 2>/dev/null || cd /; systemctl set-property --runtime pnpbox.slice MemoryMax=${BOX_MAX:-115G} 2>/dev/null; systemd-run --scope --slice=pnpbox.slice -q -p MemoryMax=$mem -p MemorySwapMax=0 timeout $tmo $q"; rc=$?
[ $rc = 255 ] && rc=76   # ssh lost mid-run (often a busy box, not a dead one): no down marker; the caller reruns it locally   # ssh lost the box mid-run: the caller reruns it locally
for f in ${outs//,/ }; do scp -q -o BatchMode=yes "$box:$f" "$f" 2>/dev/null; done
[ -n "$here" ] && rsync -a --max-size=50M -e "ssh -o BatchMode=yes" "$box:$PWD/" ./ 2>/dev/null
$S "rm -f ${ins//,/ } ${outs//,/ }" 2>/dev/null; rm -r "$tmp"
echo "$(date -u +%FT%TZ) rrun${RRUN_BG:+-bg} secs=$(( $(date +%s) - t0 )) rc=$rc $(basename "$1")" >> "$L/remote-hours.log"
exit $rc
