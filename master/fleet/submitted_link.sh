#!/bin/bash
# Master 2026-11-30: a unit whose PR opened but whose post-PR desk call failed (429) is logged
# "AUTO-SUBMITTED <slot> <id> (PR N open, rc=1 after it ...)": redo the desk call ~30 s later.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
tail -n0 -F master/leases/events.log | grep --line-buffered -E "AUTO-SUBMITTED [a-z0-9]+ L-[a-z]+-[0-9]+ \(PR [0-9]+ open, rc=" | while read -r t ev s id rest; do
  ( sleep $((30 + RANDOM % 30)); r=$(bash master/grab.sh --submitted "$id" 2>&1 | tail -1); echo "$(date -u +%T) $r" >> master/leases/submitted_link.log ) &
done
