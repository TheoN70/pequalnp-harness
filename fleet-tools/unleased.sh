#!/usr/bin/env bash
# unleased.sh <id> | --next | --demo : the narrow unleased path for ONE unit (owner's decision 2026-12-01; Master runs it).
# `tools/pnp.sh submit --unleased` (10-point floor) only when ALL hold, checked here in this order:
#   - at most UNLEASED_PER_H (3) UNLEASED-SUBMITTED lines in the last hour, and the unit not tried in the last 24 h
#     (master/leases/unleased.tried);
#   - no leased work waiting: master/leases/board/board.cand empty and the held units below the desk's capacity (UNLEASED_ANYWAY=1 skips this);
#   - unleased.py --confirm: desk/step says open, reserved, a finished proof invited; no PR open on it; no Discussion by another
#     handle naming it (an earmark);
#   - a lease attempt (grab.sh --unit <id> unl) is refused: a granted lease goes the normal leased way (grab's autosolve), logged
#     UNLEASED-LEASED, nothing more here;
#   - unleased.py --lease rebuilds its statement from our saved sibling leases (template checked on every saved sibling) and
#     size_dispatch routes it (a covered family);
#   - UNLEASED=1 autosolve.sh builds and checks it locally, runs unleased.py --confirm again right before the submit, then
#     submits with --unleased.
# events.log: UNLEASED-SKIP <id> <why> | UNLEASED-LEASED <id> | UNLEASED-SUBMITTED <id> | UNLEASED-FAIL <id> rc=N
# --next: the first unit of `unleased.py --list --max 5` (board.json), then as <id>. Exit 0 submitted or leased, 2 skipped, 1 failed.
set -u
T=$(dirname "$(readlink -f "$0")"); P=$(dirname "$(dirname "$T")"); L=${UNLEASED_LEASES:-$P/master/leases}
log() { echo "$(date -u +%H:%M:%S) $*" >> "$L/events.log"; }
skip() { log "UNLEASED-SKIP $id $*"; echo "$id: skipped: $*" >&2; exit 2; }

gates() { # the cheap local gates; prints the reason and returns 1 when one fails
  local n cap held
  n=$(bash "$T/evlog.sh" --file "$L/events.log" --since "$(date -u -d '1 hour ago' '+%Y-%m-%d %H:%M')" 2>/dev/null | grep -c " UNLEASED-SUBMITTED ")
  [ "$n" -lt "${UNLEASED_PER_H:-3}" ] || { echo "hourly cap reached ($n >= ${UNLEASED_PER_H:-3})"; return 1; }
  awk -v i="$id" -v t="$(( $(date +%s) - 86400 ))" '$1==i && $2>t {f=1} END {exit !f}' "$L/unleased.tried" 2>/dev/null && { echo "tried in the last 24 h"; return 1; }
  if [ "${UNLEASED_ANYWAY:-0}" != 1 ]; then
    [ -s "$L/board/board.cand" ] && { echo "leased work waiting (board.cand not empty)"; return 1; }
    cap=$(cat "$L/capacity" 2>/dev/null); held=$(cat "$L"/busy-* 2>/dev/null | grep -c .)
    [ -n "$cap" ] && [ "$held" -ge "$cap" ] && { echo "at the desk's capacity ($held / $cap held)"; return 1; }
  fi
  [ -s "$L/busy-unl" ] && { echo "busy-unl holds $(cat "$L/busy-unl")"; return 1; }
  return 0; }

if [ "${1:-}" = --demo ]; then   # the local gates on a fake leases dir (no desk, no GitHub)
  d=$(mktemp -d); mkdir -p "$d/board"; ok=1; UNLEASED_LEASES=$d; L=$d; id=L-meta-7
  : > "$d/events.log"; r=$(gates) || ok=0
  for i in 1 2 3; do echo "$(date -u +%H:%M:%S) UNLEASED-SUBMITTED L-meta-$i" >> "$d/events.log"; done
  r=$(gates) && ok=0; case $r in *"hourly cap"*) ;; *) ok=0;; esac
  r=$(UNLEASED_PER_H=4 gates) || ok=0
  echo "L-meta-7 $(date +%s)" > "$d/unleased.tried"; r=$(UNLEASED_PER_H=4 gates) && ok=0; case $r in *"24 h"*) ;; *) ok=0;; esac
  echo "L-meta-7 $(( $(date +%s) - 90000 ))" > "$d/unleased.tried"; r=$(UNLEASED_PER_H=4 gates) || ok=0
  echo "L-meta-99 1 auto1" > "$d/board/board.cand"; r=$(UNLEASED_PER_H=4 gates) && ok=0; case $r in *board.cand*) ;; *) ok=0;; esac
  r=$(UNLEASED_PER_H=4 UNLEASED_ANYWAY=1 gates) || ok=0; : > "$d/board/board.cand"
  echo 2 > "$d/capacity"; echo L-meta-1 > "$d/busy-auto1"; echo L-meta-2 > "$d/busy-auto2"; r=$(UNLEASED_PER_H=4 gates) && ok=0
  rm -f "$d/busy-auto2"; r=$(UNLEASED_PER_H=4 gates) || ok=0
  echo L-meta-5 > "$d/busy-unl"; r=$(UNLEASED_PER_H=4 gates) && ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "unleased.sh demo ok"; exit 0; }; echo "unleased.sh demo FAILED"; exit 1
fi

if [ "${1:-}" = --next ]; then
  id=$(python3 -I "$T/unleased.py" --list --max 5 2>/dev/null | awk 'NR==1{print $1}')
  [ -n "$id" ] || { echo "no invited, covered, free reserved unit now" >&2; exit 2; }
  exec "$0" "$id"
fi
id=${1:-}; [[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "usage: unleased.sh <L-xxx-N> | --next | --demo" >&2; exit 1; }
why=$(gates) || skip "$why"
python3 -I "$T/unleased.py" --confirm "$id" >&2 || skip "not invited, PR open or earmarked"
echo "$id $(date +%s)" >> "$L/unleased.tried"
bash "$P/master/grab.sh" --unit "$id" unl; rc=$?   # a lease, if the desk grants one, always wins
[ $rc = 0 ] && { log "UNLEASED-LEASED $id (lease granted: the normal leased path runs)"; exit 0; }
[ $rc = 4 ] || skip "lease attempt failed (grab.sh rc=$rc), not a refusal"
mkdir -p "$L/unleased"; j=$L/unleased/$id.json
python3 -I "$T/unleased.py" --lease "$id" "$j" >&2 || skip "no statement (family not rebuilt or not routed)"
UNLEASED=1 bash "$T/autosolve.sh" "$j" >> "$L/auto-$id.log" 2>&1; rc=$?
if [ $rc = 0 ]; then log "UNLEASED-SUBMITTED $id (log leases/auto-$id.log)"; exit 0; fi
log "UNLEASED-FAIL $id rc=$rc (log leases/auto-$id.log)"; exit 1
