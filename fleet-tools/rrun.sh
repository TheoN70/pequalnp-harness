#!/usr/bin/env bash
# Run one heavy search on the remote box (address in gitignored master/leases/box or PNP_BOX), same absolute paths there.
#   rrun.sh [-m 6G] [-t 30m] -i in1,in2 -o out1,out2 -- <cmd> [args...]
# Inputs are copied to the same path on the box (a lease JSON loses its "lease" field: the box never holds desk access),
# outputs copied back; stdout/stderr and the exit code are the command's. fleet-tools is mirrored and built on the box
# (rrun.sh --sync). Box unreachable: exit 76, the caller runs locally. Remote time logged in master/leases/remote-hours.log.
set -u
T=$(dirname "$(readlink -f "$0")"); PENP=$(dirname "$(dirname "$T")"); L=$PENP/master/leases
box=${PNP_BOX:-$(cat "$L/box" 2>/dev/null)}; [ -n "$box" ] || exit 76
S="ssh -o BatchMode=yes -o ConnectTimeout=10 -o ServerAliveInterval=30 -o ServerAliveCountMax=6 $box"   # a dead box ends a run within ~1 min
down=$L/box.down; [ -n "$(find "$down" -mmin -5 2>/dev/null)" ] && exit 76   # box seen down < 5 min ago: local at once
if [ "${1:-}" = --sync ]; then   # tools only: never master/ (leases)
  rsync -a --delete --exclude sat-venv --exclude __pycache__ -e "ssh -o BatchMode=yes" "$T/" "$box:$T/" && $S "ln -sfn harness/fleet-tools $PENP/fleet-tools; ln -sfn harness/master $PENP/master; cd $T && make -s >/dev/null && { [ -x sat-venv/bin/python ] || { python3 -m venv sat-venv && sat-venv/bin/pip -q install -r requirements.txt; }; }"; exit; fi
mem=6G tmo=30m ins= outs=
while [ $# -gt 0 ] && [ "$1" != -- ]; do case $1 in -m) mem=$2;; -t) tmo=$2;; -i) ins=$2;; -o) outs=$2;; esac; shift 2; done; shift
# down = 2 failed probes in a row within 2 min (Orchestrator 2026-11-28: one slow probe on a busy box sent everything local)
if $S true 2>/dev/null; then rm -f "$L/box.fail1"; else
  [ -n "$(find "$L/box.fail1" -mmin -2 2>/dev/null)" ] && touch "$down" || touch "$L/box.fail1"; exit 76; fi
# at most RRUN_MAX (20) jobs on the box at once; a job waits up to 2 min for a slot, then the caller runs it locally
slot=; for w in $(seq 0 24); do for i in $(seq 1 "${RRUN_MAX:-20}"); do exec 6>"$L/boxjob.$i"; flock -n 6 && { slot=$i; break 2; }; done; sleep 5; done
[ -n "$slot" ] || exit 76
[ -n "${RRUN_NOSYNC:-}" ] || flock "$L/box-sync.lock" "$0" --sync >/dev/null 2>&1   # incremental: other sessions edit fleet-tools, the box must never run a stale copy
t0=$(date +%s); tmp=$(mktemp -d)
for f in ${ins//,/ }; do
  src=$f; if python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if "lease" in d else 1)' "$f" 2>/dev/null; then
    src=$tmp/$(basename "$f"); python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); d.pop("lease"); json.dump(d, open(sys.argv[2], "w"))' "$f" "$src"; fi
  $S "mkdir -p '$(dirname "$f")'" && scp -q -o BatchMode=yes "$src" "$box:$f" || exit 76; done
for f in ${outs//,/ }; do $S "mkdir -p '$(dirname "$f")'"; done
q=; for a in "$@"; do q="$q '${a//\'/\'\\\'\'}'"; done
$S "cd '$PWD' 2>/dev/null || cd /; systemd-run --scope -q -p MemoryMax=$mem -p MemorySwapMax=0 timeout $tmo $q"; rc=$?
[ $rc = 255 ] && rc=76   # ssh lost mid-run (often a busy box, not a dead one): no down marker; the caller reruns it locally   # ssh lost the box mid-run: the caller reruns it locally
for f in ${outs//,/ }; do scp -q -o BatchMode=yes "$box:$f" "$f" 2>/dev/null; done
$S "rm -f ${ins//,/ } ${outs//,/ }" 2>/dev/null; rm -r "$tmp"
echo "$(date -u +%FT%TZ) rrun secs=$(( $(date +%s) - t0 )) rc=$rc $(basename "$1")" >> "$L/remote-hours.log"
exit $rc
