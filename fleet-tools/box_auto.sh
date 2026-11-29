#!/usr/bin/env bash
# Start / stop the remote compile box by the Orchestrator's rule (owner's OK, 2026-11-28). Master's board loop calls it each minute.
#   box_auto.sh            one decision now        box_auto.sh --demo   self-check with a fake scw on PATH
# Start: box stopped and board.cand (covered offerable units) > 12, or >= 5 for over 5 min; at most 2 starts per hour.
# Stop: box running, no rrun / rcompile job for 60 min and none running, started > 60 min ago.
# Instance "<server-id> <zone>" read from gitignored master/leases/box.scw (never from this repo). Never creates,
# resizes or deletes. Each start / stop: a line in master/leases/box-auto.log and one in master/leases/box-journal.txt.
set -u
T=$(dirname "$(readlink -f "$0")"); L=${BOX_LEASES:-$(dirname "$T")/master/leases}
W=${BOX_WORK:-$(dirname "$(dirname "$T")")/work}
held() { cat "$L"/busy-* 2>/dev/null | grep -q . && ls "$L"/busy-* 2>/dev/null | grep -vE "busy-(auto|park|hold)" | xargs -r cat | grep -q .; }   # a lane / Research unit
research() { [ -n "$(find "$W"/*/STATUS.md -mmin -30 2>/dev/null | head -1)" ]; }
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); mkdir -p "$d/bin" "$d/board"; echo "srv-1 nl-ams-1" > "$d/box.scw"
  printf '#!/bin/sh\necho "$*" >> %s/scw.calls\ncase "$*" in *"server get"*) echo "{\\"state\\": \\"$(cat %s/state)\\"}";; *start*) echo running > %s/state;; *stop*) echo stopped > %s/state;; esac\n' "$d" "$d" "$d" "$d" > "$d/bin/scw"; chmod +x "$d/bin/scw"
  run() { BOX_LOAD=${BOX_LOAD:-0} BOX_WORK=${BOX_WORK:-$d/nowork} BOX_DEMO=1 PATH="$d/bin:$PATH" BOX_LEASES="$d" BOX_BOARD="$d/board/board.cand" "$0"; }
  ok=1; echo stopped > "$d/state"
  seq 3 > "$d/board/board.cand"; run; grep -q start "$d/scw.calls" 2>/dev/null && ok=0             # 3: no start
  seq 13 > "$d/board/board.cand"; run; [ "$(cat "$d/state")" = running ] || ok=0                     # 13: start
  run; [ "$(grep -c start "$d/scw.calls")" = 1 ] || ok=0                                              # running: no second start
  touch -d '-2 hours' "$d/box-auto.log"; sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"   # started long ago, no job
  run; [ "$(cat "$d/state")" = stopped ] || ok=0                                                     # idle 60 min: stop
  echo "$(date -u +%FT%TZ) START x" >> "$d/box-auto.log"; echo "$(date -u +%FT%TZ) START y" >> "$d/box-auto.log"
  run; [ "$(cat "$d/state")" = stopped ] || ok=0                                                     # 2 starts this hour: no third
  grep -q "BOX START (auto)" "$d/box-journal.txt" && grep -q "BOX STOP (auto)" "$d/box-journal.txt" || ok=0
  echo stopped > "$d/state"; : > "$d/box-auto.log"; : > "$d/board/board.cand"
  BOX_Q=1 run; [ "$(cat "$d/state")" = stopped ] || ok=0                                          # queue just seen: wait 3 min
  echo $(( $(date +%s) - 200 )) > "$d/box-auto.qsince"; BOX_Q=1 run; [ "$(cat "$d/state")" = running ] || ok=0   # queue > 3 min: start
  echo stopped > "$d/state"; echo "$(date -u +%FT%TZ) STOP x" >> "$d/box-auto.log"; run; echo running > "$d/state"   # started by hand after a STOP
  run; [ "$(cat "$d/state")" = running ] && tail -1 "$d/box-auto.log" | grep -q SEEN || ok=0                # SEEN, not stopped
  echo 59999 > "$d/busy-normal2"; sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"; run; [ "$(cat "$d/state")" = running ] || ok=0   # lane holds a unit: no stop
  : > "$d/busy-normal2"; mkdir -p "$d/work/x"; touch "$d/work/x/STATUS.md"; BOX_WORK="$d/work" run; [ "$(cat "$d/state")" = running ] || ok=0   # Research active: no stop
  echo stopped > "$d/state"; : > "$d/box-auto.log"; rm -f "$d/box-auto.qsince"; echo 7 > "$d/busy-normal"
  BOX_LOAD=12 run; echo $(( $(date +%s) - 200 )) > "$d/box-auto.qsince"; BOX_LOAD=12 run; [ "$(cat "$d/state")" = running ] || ok=0   # lane unit + load 12 > 3 min: start
  rm -rf "$d"; [ $ok = 1 ] && { echo "box_auto demo ok"; exit 0; }; echo "box_auto demo FAILED"; exit 1
fi
[ -s "$L/box.scw" ] || exit 0
read -r id zone < "$L/box.scw"; zone=${zone:-nl-ams-1}
exec 9>"$L/box-auto.lock"; flock -n 9 || exit 0
st=$(scw instance server get "$id" zone="$zone" -o json 2>/dev/null | python3 -I -c 'import json,sys
try: print(json.load(sys.stdin).get("state",""))
except Exception: pass')
[ -n "$st" ] || { echo "$(date -u +%FT%TZ) box_auto: no state from scw (unreachable or not JSON): nothing done" >&2; exit 0; }
prev=$(cat "$L/box-auto.state" 2>/dev/null); echo "$st" > "$L/box-auto.state"
if [ "$st" = running ] && [ "$prev" != running ]; then   # Orchestrator 2026-11-29: a hand start at 05:47 was stopped at 05:48 (last SEEN was yesterday's)
  grep -qE " START " <(tail -1 "$L/box-auto.log" 2>/dev/null) || { echo "$(date -u +%FT%TZ) SEEN running (started by hand): stop not before 60 min idle" >> "$L/box-auto.log"; exit 0; }; fi
now=$(date +%s); ago() { echo $(( now - $(date -d "$1" +%s 2>/dev/null || echo 0) )); }
note() { echo "$(date -u +%FT%TZ) $1 $2" >> "$L/box-auto.log"; echo "- $(date -u +%H:%M) UTC: BOX $1 (auto): $2" >> "$L/box-journal.txt"; }
n=$(grep -c . "${BOX_BOARD:-$L/board/board.cand}" 2>/dev/null); n=${n:-0}
if [ "$st" = stopped ] || [ "$st" = stopped_in_place ]; then
  if [ "$n" -ge 5 ]; then [ -e "$L/box-auto.since" ] || date +%s > "$L/box-auto.since"; else rm -f "$L/box-auto.since"; fi
  # local queue (Orchestrator 2026-11-29): >= 3 full one-NOT runs (one holds the lock, >= 2 wait) or load > 17 (> 3 runs past the 14 cores)
  # ponytail: process count and loadavg as proxies for "waiting on heavy.lock / a core"; BOX_Q forces it in --demo
  ld=${BOX_LOAD:-$(cut -d' ' -f1 /proc/loadavg)}
  q=${BOX_Q:-$( { [ "$(pgrep -fc "[o]nenot_sol_gen.py .*\.lean$")" -ge 3 ] || awk -v l="$ld" 'BEGIN{exit !(l > 17)}' || { held && awk -v l="$ld" 'BEGIN{exit !(l > 10)}'; }; } && echo 1 || echo 0)}   # owner 2026-11-29: lane / Research unit and load > 10
  if [ "$q" = 1 ]; then [ -e "$L/box-auto.qsince" ] || date +%s > "$L/box-auto.qsince"; else rm -f "$L/box-auto.qsince"; fi
  [ -e "$L/box-auto.qsince" ] && [ $(( now - $(cat "$L/box-auto.qsince") )) -ge 180 ] && { n="queue"; long=1; }
  [ "${long:-0}" = 1 ] || long=0; [ -e "$L/box-auto.since" ] && [ $(( now - $(cat "$L/box-auto.since") )) -ge 300 ] && long=1
  [ "$n" = queue ] || [ "$n" -gt 12 ] || [ $long = 1 ] || exit 0
  starts=0; while read -r ts what _; do [ "$what" = START ] && [ "$(ago "$ts")" -lt 3600 ] && starts=$((starts + 1)); done < <(cat "$L/box-auto.log" 2>/dev/null)
  [ $starts -ge 2 ] && exit 0   # no flapping: at most 2 starts an hour
  scw instance server start "$id" zone="$zone" -w >/dev/null 2>&1 && { rm -f "$L/box-auto.since" "$L/box.down"; note START "$([ "$n" = queue ] && echo "local heavy queue for 3 min" || echo "$n covered offerable units on the board")"; rm -f "$L/box-auto.qsince"; }
elif [ "$st" = running ]; then
  # hourly sweep of box scratch older than 24 h (Orchestrator 2026-11-29); rrun.sh --sweep never touches the clone, tools or venvs
  [ -z "${BOX_DEMO:-}" ] && [ -z "$(find "$L/box-sweep.stamp" -mmin -60 2>/dev/null)" ] && { touch "$L/box-sweep.stamp"; { date -u +%FT%TZ; "$T/rrun.sh" --sweep; } >> "$L/box-sweep.log" 2>&1; }
  [ -z "${BOX_DEMO:-}" ] && pgrep -f "[r]run.sh|[r]compile.sh" >/dev/null && exit 0
  held && exit 0; research && exit 0   # owner 2026-11-29: never stop while a lane holds a unit or a Research session works
  last=$(grep -E " (rrun|rcompile) " "$L/remote-hours.log" 2>/dev/null | grep -v " true$" | tail -1 | cut -d' ' -f1)
  grep -E " (START|SEEN|STOP) " "$L/box-auto.log" 2>/dev/null | tail -1 | grep -q " STOP " && { echo "$(date -u +%FT%TZ) SEEN running after our STOP (started by hand): stop not before 60 min idle" >> "$L/box-auto.log"; exit 0; }   # Master 2026-11-29
  started=$(grep -E " (START|SEEN) " "$L/box-auto.log" 2>/dev/null | tail -1 | cut -d' ' -f1)
  [ -z "$started" ] && { echo "$(date -u +%FT%TZ) SEEN running (started by hand): stop not before 60 min idle" >> "$L/box-auto.log"; exit 0; }
  [ -n "$last" ] && [ "$(ago "$last")" -lt 3600 ] && exit 0
  [ -n "$started" ] && [ "$(ago "$started")" -lt 3600 ] && exit 0
  scw instance server stop "$id" zone="$zone" -w >/dev/null 2>&1 && note STOP "no remote job for 60 min"
fi
