#!/usr/bin/env bash
# box_wait.sh <unit id> <route> [wait s]: a route that needs the remote box (dek_fit's M = 14 compile, ...) found it down.
# Appends "<id> <epoch> <route>" to master/leases/box.need (box_auto.sh starts the box while that file is < 15 min old),
# then waits up to BOX_NEED_WAIT_S (360) s for a fresh master/leases/box.up (grab.sh probes the box once a minute; a start
# takes ~2 min). Exit 0 box up, 2 still down (the caller gives up as before). Orchestrator 2026-11-30: 49225 (M = 14) was
# leased by desk/next with the box off and released rc 2 in 2 min; any lease path can do that, so the route asks for the box.
#   box_wait.sh --demo   self-check (fake leases dir, short waits)
set -u
T=$(dirname "$(readlink -f "$0")"); L=${BOX_LEASES:-$(dirname "$T")/master/leases}
up() { [ -s "$L/box" ] && [ -e "$L/box.up" ] && [ $(( $(date +%s) - $(stat -c %Y "$L/box.up") )) -le "${BOX_UP_MAX_S:-180}" ]; }
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; ok=1
  echo host > "$d/box"
  BOX_LEASES=$d BOX_NEED_WAIT_S=2 BOX_POLL_S=1 "$0" L-meta-1 demo 2>/dev/null && ok=0            # down: rc 2 after the wait
  grep -q "^L-meta-1 [0-9]* demo$" "$d/box.need" || ok=0                                          # need written
  echo "L-meta-0 $(( $(date +%s) - 4000 )) demo" >> "$d/box.need"; BOX_LEASES=$d BOX_NEED_WAIT_S=0 "$0" L-meta-4 demo 2>/dev/null
  grep -q L-meta-0 "$d/box.need" && ok=0; grep -q L-meta-4 "$d/box.need" && grep -q L-meta-1 "$d/box.need" || ok=0   # > 1 h old pruned
  touch "$d/box.up"; BOX_LEASES=$d BOX_NEED_WAIT_S=2 "$0" L-meta-2 demo || ok=0                   # up: rc 0 at once
  grep -q L-meta-2 "$d/box.need" && ok=0                                                          # no need line when up
  touch -d '-10 min' "$d/box.up"; ( sleep 1; touch "$d/box.up" ) & BOX_LEASES=$d BOX_NEED_WAIT_S=5 BOX_POLL_S=1 "$0" L-meta-3 demo 2>/dev/null || ok=0; wait   # comes up while waiting
  rm -f "$d/box.up"; echo "$(date +%s) Resource out of stock" > "$d/box.nostock"; t=$(date +%s); BOX_LEASES=$d BOX_NEED_WAIT_S=20 BOX_POLL_S=1 "$0" L-meta-6 demo 2>/dev/null && ok=0
  [ $(( $(date +%s) - t )) -lt 5 ] || ok=0                                                        # box.nostock fresh: gives up at once, not after the wait
  rm -f "$d/box.nostock" "$d/box.need"; touch "$d/box.owner-hold"; t=$(date +%s); BOX_LEASES=$d BOX_NEED_WAIT_S=20 BOX_POLL_S=1 "$0" L-meta-7 demo 2>/dev/null && ok=0
  [ $(( $(date +%s) - t )) -lt 5 ] && [ ! -e "$d/box.need" ] || ok=0                              # owner hold: gives up at once, writes no need line
  [ $ok = 1 ] && echo "box_wait demo ok" || { echo "box_wait demo FAILED"; exit 1; }; exit 0
fi
id=${1:?unit id}; route=${2:?route}; w=${3:-${BOX_NEED_WAIT_S:-360}}
up && exit 0
[ -s "$L/box" ] || { echo "box_wait: no box configured" >&2; exit 2; }
# owner 2026-12-02: master/leases/box.owner-hold = the box stays stopped until his explicit go: give up at once, no box.need line
[ -e "$L/box.owner-hold" ] && { echo "box_wait: box held by the owner (box.owner-hold): not asking, not waiting" >&2; exit 2; }
n=$(date +%s); { awk -v t=$((n - 3600)) '$2 >= t' "$L/box.need" 2>/dev/null; echo "$id $n $route"; } > "$L/box.need.$$" && mv -f "$L/box.need.$$" "$L/box.need"   # lines < 1 h old kept (Harness2)
# Harness2 2026-12-02: box_auto.sh writes "<epoch> <message>" to box.nostock on every failed start ("Resource out of stock": no capacity to start a stopped
# instance): the wait is pointless then, the caller gives up at once (the need line stays, so the box starts when stock is back)
nostock() { [ -s "$L/box.nostock" ] && [ $(( $(date +%s) - $(cut -d' ' -f1 "$L/box.nostock") )) -lt 120 ]; }
echo "box_wait: box down, box.need written for $id ($route); waiting up to $w s for box.up" >&2
nostock && { echo "box_wait: the box cannot start now ($(cut -d' ' -f2- "$L/box.nostock")): not waiting" >&2; exit 2; }
t0=$(date +%s)
while [ $(( $(date +%s) - t0 )) -lt "$w" ]; do sleep "${BOX_POLL_S:-10}"; up && { echo "box_wait: box up after $(( $(date +%s) - t0 )) s" >&2; exit 0; }
  nostock && { echo "box_wait: the box cannot start now ($(cut -d' ' -f2- "$L/box.nostock")): giving up" >&2; exit 2; }; done
echo "box_wait: box still down after $w s" >&2; exit 2
