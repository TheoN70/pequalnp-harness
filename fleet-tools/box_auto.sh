#!/usr/bin/env bash
# Start / stop the remote compile box by the Orchestrator's rule (owner's OK, 2026-11-28). Master's board loop calls it each minute.
#   box_auto.sh            one decision now        box_auto.sh --demo   self-check with a fake scw on PATH
# Start: box stopped and board.cand (covered offerable units) > 12, or >= 5 for over 5 min, or >= 12 offerable monotone 7-input value
# tables with no value7_k.tsv verdict (the witness pre-pass runs on the box); at most 2 starts per hour; never while
# master/leases/board/deskhold.until holds a future epoch (desk paused, written by the board loop). Also (Orchestrator 2026-11-30)
# when master/leases/box.need has a line < 15 min old: a held unit's route needs the box (box_wait.sh, e.g. dek_fit at M = 14);
# that start ignores the desk hold and the throttle (the unit is already ours), not the 2-an-hour cap; no stop while it holds.
# Stop: box running, no unit in busy-auto8..20 (box-only slots), no rrun / rcompile job for BOX_IDLE_MIN (60; was 30 from 2026-11-30 to 2026-12-02: a stopped instance can fail to start, "Resource out of stock", owner's "stop after 1 h idle") min and none running,
# started > BOX_IDLE_MIN min ago; jobs
# tagged RRUN_BG=1 (logged rrun-bg / rcompile-bg: value7_wit, value7_cache) count for neither, while < 12 value7 tables wait
# for a verdict (Orchestrator 2026-11-30: the box ran 5 h 20 min, kept "busy" by cache loops with nothing to lease).
# Throttled (a check-queue UNIT-REFUSED / NEXT-EMPTY in events.log with no desk LEASED after it, < THROTTLE_MAX_H (4) h old;
# Orchestrator 2026-11-29: a 15-min gate lapsed while the board loop made no new attempt): no start,
# and a running box stops after 15 idle min (Orchestrator 2026-11-29: started 16:32:58 for 94 units, our lease refused 1 s later, idle 1 h).
# Instance "<server-id> <zone>" read from gitignored master/leases/box.scw (never from this repo). Never creates,
# resizes or deletes. Each start / stop: a line in master/leases/box-auto.log and one in master/leases/box-journal.txt.
set -u
T=$(dirname "$(readlink -f "$0")"); L=${BOX_LEASES:-$(dirname "$T")/master/leases}
W=${BOX_WORK:-$(dirname "$(dirname "$T")")/work}
held() { cat "$L"/busy-* 2>/dev/null | grep -q . && ls "$L"/busy-* 2>/dev/null | grep -vE "busy-(auto|park|hold)" | xargs -r cat | grep -q .; }   # a lane / Research unit
research() { [ -n "$(find "$W"/*/STATUS.md -mmin -30 2>/dev/null | head -1)" ]; }
box_slots() { # a unit held in auto8..auto20: those slots and their worktrees (AUTO_PAR 20) exist only while the box is up (Master 2026-11-30
  # 14:16: stopped under 18 held auto units, 113474 / 113619 then failed "all autosolve worktrees busy"); value7 units work locally
  # (cached witness + local check), so "no unit rrun for 30 min" did not mean idle
  local f; for f in "$L"/busy-auto8 "$L"/busy-auto9 "$L"/busy-auto1[0-9] "$L"/busy-auto20; do [ -s "$f" ] && grep -q . "$f" && return 0; done; return 1; }
v7unjudged() { # offerable monotone 7-input value tables with no verdict in value7_k.tsv: the witness pre-pass needs the box
  # (Orchestrator 2026-11-30: box off -> no witness -> board_watch offers nothing -> board.cand < 12 -> no start: deadlock)
  if [ -n "${BOX_V7:-}" ] || [ -n "${BOX_DEMO:-}" ]; then echo "${BOX_V7:-0}"; return; fi
  python3 -I -c 'import json,os,re,sys
sys.path.insert(0, sys.argv[1]); import board_watch as b
v = b.value7_ok(); n = 0
for g in json.load(open(sys.argv[2])).get("gaps", []):
    m = re.match(r"The 7-input function with table (\d+) ", g.get("title", ""))
    if m and g.get("offerable") is True and m[1] not in v and b.mono7(int(m[1])): n += 1
print(n)' "$T" "$L/board.json" 2>/dev/null || echo 0; }
fg_jobs() { # rrun / rcompile running for a unit; pre-lease cache jobs (RRUN_BG=1: value7_wit, value7_cache) do not keep the box up
  local p; for p in $(pgrep -f "[r]run.sh|[r]compile.sh"); do tr '\0' '\n' < "/proc/$p/environ" 2>/dev/null | grep -qx "RRUN_BG=1" || return 0; done; return 1; }
throttled() { # the desk refuses our leases while our PRs wait in the check queue, until a lease succeeds; a LEASED line written by
  # an AUTO-HANDOFF (unit moved between our slots, no desk call) does not count. events.log times are HH:MM:SS UTC, age taken mod 24 h
  local t a; t=$(tail -n 20000 "${BOX_EVENTS:-$L/events.log}" 2>/dev/null | awk '$1 ~ /^[0-9:]{8}$/ {
      if (($2 == "UNIT-REFUSED" || $2 == "NEXT-EMPTY") && tolower($0) ~ /pull request waiting for its check|steps you took have a pull request waiting/) r = $1
      else if ($2 == "LEASED" && p != "AUTO-HANDOFF") r = ""
      p = $2 } END { print r }')
  [ -n "$t" ] || return 1
  a=$(( ( $(date -u +%s) - $(date -u -d "$t" +%s) + 86400 ) % 86400 )); [ "$a" -lt $(( ${THROTTLE_MAX_H:-4} * 3600 )) ]; }
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); mkdir -p "$d/bin" "$d/board"; echo "srv-1 nl-ams-1" > "$d/box.scw"
  printf '#!/bin/sh\necho "$*" >> %s/scw.calls\ncase "$*" in *"server get"*) echo "{\\"state\\": \\"$(cat %s/state)\\"}";; *start*) [ -e %s/nostock ] && { echo "Resource out of stock POP2-32C-128G" >&2; exit 1; }; echo running > %s/state;; *stop*) echo stopped > %s/state;; esac\n' "$d" "$d" "$d" "$d" "$d" > "$d/bin/scw"; chmod +x "$d/bin/scw"
  run() { BOX_IDLE_MIN=${DEMO_IDLE:-30} BOX_EVENTS=$d/events.log BOX_LOAD=${BOX_LOAD:-0} BOX_WORK=${BOX_WORK:-$d/nowork} BOX_DEMO=1 PATH="$d/bin:$PATH" BOX_LEASES="$d" BOX_BOARD="$d/board/board.cand" "$0"; }
  ok=1; echo stopped > "$d/state"
  seq 3 > "$d/board/board.cand"; run; grep -q start "$d/scw.calls" 2>/dev/null && ok=0             # 3: no start
  echo $(( $(date +%s) + 600 )) > "$d/board/deskhold.until"; seq 13 > "$d/board/board.cand"; run; BOX_V7=20 run   # desk paused: no start
  [ "$(cat "$d/state")" = stopped ] && [ "$(grep -c DESKHOLD "$d/box-auto.log")" = 1 ] || ok=0          # ... logged once
  echo $(( $(date +%s) - 1 )) > "$d/board/deskhold.until"                                             # hold over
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
  # throttle: a check-queue refusal < 15 min old blocks a start; older, or a newer refusal of another kind, does not
  rm -f "$d/busy-normal" "$d/box-auto.qsince"; echo stopped > "$d/state"; : > "$d/box-auto.log"; seq 13 > "$d/board/board.cand"
  Q="(unit): 8 steps you took have a pull request waiting for its check, and the check queue is about 2.9 hours long"
  echo "$(date -u -d '-5 min' +%T) UNIT-REFUSED auto1 L-meta-1 $Q" > "$d/events.log"; run
  [ "$(cat "$d/state")" = stopped ] && grep -q THROTTLED "$d/box-auto.log" || ok=0
  run; [ "$(grep -c THROTTLED "$d/box-auto.log")" = 1 ] || ok=0                                       # logged once, not every minute
  echo "$(date -u -d '-3 min' +%T) NEXT-EMPTY normal retry_after=60 note=nothing offered" >> "$d/events.log"; run
  [ "$(cat "$d/state")" = stopped ] || ok=0                                                          # another refusal: still throttled
  echo "$(date -u -d '-2 min' +%T) AUTO-HANDOFF auto3 normal L-meta-2 (orphan)" >> "$d/events.log"; echo "$(date -u -d '-2 min' +%T) LEASED normal L-meta-2 x.json" >> "$d/events.log"; run
  [ "$(cat "$d/state")" = stopped ] || ok=0                                                          # a handoff's LEASED: still throttled
  echo "$(date -u -d '-1 min' +%T) LEASED auto1 L-meta-3 x.json (Master, --unit unit)" >> "$d/events.log"; run
  [ "$(cat "$d/state")" = running ] || ok=0                                                          # a desk lease after it: start
  echo stopped > "$d/state"; : > "$d/box-auto.log"; echo "$(date -u -d '-40 min' +%T) UNIT-REFUSED auto1 L-meta-1 $Q" > "$d/events.log"; run
  [ "$(cat "$d/state")" = stopped ] || ok=0                                                          # 40 min old, no LEASED after it: throttled
  echo "$(date -u -d '-30 min' +%T) LEASED auto1 L-meta-4 x.json" >> "$d/events.log"; run
  [ "$(cat "$d/state")" = running ] || ok=0                                                          # LEASED after it: start
  echo stopped > "$d/state"; : > "$d/box-auto.log"; echo "$(date -u -d '-5 hours' +%T) UNIT-REFUSED auto1 L-meta-1 $Q" > "$d/events.log"; run
  [ "$(cat "$d/state")" = running ] || ok=0                                                          # past THROTTLE_MAX_H: start
  : > "$d/events.log"
  # stops: 20 min after START, idle: kept (30 min rule), stopped when throttled (15); 40 min after START: stopped
  echo "$(date -u -d '-20 min' +%FT%TZ) START x" > "$d/box-auto.log"; run; [ "$(cat "$d/state")" = running ] || ok=0
  echo "$(date -u -d '-1 min' +%T) UNIT-REFUSED auto1 L-meta-1 $Q" > "$d/events.log"; run
  [ "$(cat "$d/state")" = stopped ] && tail -1 "$d/box-auto.log" | grep -q "STOP.*throttled" || ok=0
  : > "$d/events.log"; echo running > "$d/state"; echo running > "$d/box-auto.state"; echo "$(date -u -d '-40 min' +%FT%TZ) START x" > "$d/box-auto.log"; run
  [ "$(cat "$d/state")" = stopped ] || ok=0
  # value7 (Orchestrator 2026-11-30): unjudged tables start the box; rrun-bg / rcompile-bg lines do not keep it up
  : > "$d/events.log"; echo stopped > "$d/state"; : > "$d/box-auto.log"; : > "$d/board/board.cand"
  BOX_V7=5 run; [ "$(cat "$d/state")" = stopped ] || ok=0                                            # 5 unjudged: no start
  BOX_V7=20 run; [ "$(cat "$d/state")" = running ] && tail -1 "$d/box-auto.log" | grep -q "20 offerable value7 tables" || ok=0   # 20: start
  sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"; echo "$(date -u +%FT%TZ) rrun-bg secs=30 rc=0 sh" > "$d/remote-hours.log"
  echo "$(date -u +%FT%TZ) rcompile-bg files=40 secs=200 x.lean" >> "$d/remote-hours.log"
  BOX_V7=20 run; [ "$(cat "$d/state")" = running ] || ok=0                                           # still unjudged: no stop
  BOX_V7=0 run; [ "$(cat "$d/state")" = stopped ] || ok=0                                            # only bg jobs, none unjudged: stop
  echo running > "$d/state"; echo "$(date -u +%FT%TZ) START z" >> "$d/box-auto.log"; sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"
  echo "$(date -u +%FT%TZ) rrun secs=30 rc=0 python3" >> "$d/remote-hours.log"; BOX_V7=0 run; [ "$(cat "$d/state")" = running ] || ok=0   # a unit's rrun: kept
  echo running > "$d/state"; echo "$(date -u +%FT%TZ) START w" >> "$d/box-auto.log"; sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"; : > "$d/remote-hours.log"
  echo L-meta-9 > "$d/busy-auto12"; run; [ "$(cat "$d/state")" = running ] || ok=0                    # a unit in auto12: no stop
  : > "$d/busy-auto12"; echo L-meta-8 > "$d/busy-auto3"; run; [ "$(cat "$d/state")" = stopped ] || ok=0   # only auto1-7 held: stop
  grep -q "UNJUDGED 20 box=down" "$d/box-auto-unjudged.log" && grep -q "UNJUDGED 20 box=up" "$d/box-auto-unjudged.log" || ok=0   # per-minute UNJUDGED lines
  grep -q UNJUDGED "$d/box-auto.log" && ok=0                                                          # never in box-auto.log
  # box.need (Orchestrator 2026-11-30): a fresh line starts the box even under a desk hold; a stale one does not; no stop while fresh
  : > "$d/busy-auto3"; echo stopped > "$d/state"; : > "$d/box-auto.log"; : > "$d/board/board.cand"; : > "$d/events.log"
  echo "L-meta-5 $(( $(date +%s) - 1200 )) dek_fit" > "$d/box.need"; run; [ "$(cat "$d/state")" = stopped ] || ok=0   # 20 min old: no start
  echo $(( $(date +%s) + 600 )) > "$d/board/deskhold.until"; echo "L-meta-6 $(date +%s) dek_fit" >> "$d/box.need"; run
  [ "$(cat "$d/state")" = running ] && tail -1 "$d/box-auto.log" | grep -q "L-meta-6 need the box" || ok=0                # fresh: start, hold ignored
  rm -f "$d/board/deskhold.until"; sed -i 's/^[^ ]*/2000-01-01T00:00:00Z/' "$d/box-auto.log"; run; [ "$(cat "$d/state")" = running ] || ok=0   # need fresh: no stop
  rm -f "$d/box.need"; run; [ "$(cat "$d/state")" = stopped ] || ok=0                                                  # need gone, idle: stop
  # need right after a STOP (Orchestrator 2026-12-02: 125141 asked 2 min after the 02:48 STOP): the box starts
  : > "$d/box.need"; echo stopped > "$d/state"; echo "$(date -u -d '-2 min' +%FT%TZ) STOP no remote job for 30 min" > "$d/box-auto.log"; rm -f "$d/board/deskhold.until"
  echo "L-meta-7 $(date +%s) sixval" > "$d/box.need"; run; [ "$(cat "$d/state")" = running ] && tail -1 "$d/box-auto.log" | grep -q "L-meta-7 need the box" || ok=0
  # no capacity (Scaleway "Resource out of stock"): logged once, box.nostock refreshed each try, cleared by a later start
  echo stopped > "$d/state"; : > "$d/box-auto.log"; touch "$d/nostock"; run; run
  [ "$(cat "$d/state")" = stopped ] && [ "$(grep -c START-FAILED "$d/box-auto.log")" = 1 ] && grep -q "out of stock" "$d/box.nostock" && grep -q "BOX START FAILED" "$d/box-journal.txt" || ok=0
  rm -f "$d/nostock"; run; [ "$(cat "$d/state")" = running ] && [ ! -e "$d/box.nostock" ] || ok=0
  grep -q 'BOX_IDLE_MIN:-60' "$0" || ok=0                                                              # the default is 60 min
  : > "$d/box.need"; echo running > "$d/state"; echo running > "$d/box-auto.state"; echo "$(date -u -d '-40 min' +%FT%TZ) START x" > "$d/box-auto.log"
  DEMO_IDLE=60 run; [ "$(cat "$d/state")" = running ] || ok=0                                           # 40 min idle: kept at 60
  echo "$(date -u -d '-70 min' +%FT%TZ) START x" > "$d/box-auto.log"; DEMO_IDLE=60 run; [ "$(cat "$d/state")" = stopped ] || ok=0   # 70 min: stopped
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
  grep -qE " START " <(tail -1 "$L/box-auto.log" 2>/dev/null) || { echo "$(date -u +%FT%TZ) SEEN running (started by hand): stop not before ${BOX_IDLE_MIN:-60} min idle" >> "$L/box-auto.log"; exit 0; }; fi
idle=${BOX_IDLE_MIN:-60}; thr=0; throttled && { thr=1; idle=$(( idle < 15 ? idle : 15 )); }
now=$(date +%s); ago() { echo $(( now - $(date -d "$1" +%s 2>/dev/null || echo 0) )); }
note() { echo "$(date -u +%FT%TZ) $1 $2" >> "$L/box-auto.log"; echo "- $(date -u +%H:%M) UTC: BOX $1 (auto): $2" >> "$L/box-journal.txt"; }
n=$(grep -c . "${BOX_BOARD:-$L/board/board.cand}" 2>/dev/null); n=${n:-0}
need=$(awk -v t=$((now - 900)) '$2 >= t {print $1}' "$L/box.need" 2>/dev/null | sort -u | tr "\n" " "); need=${need% }   # box_wait.sh lines < 15 min old
v7=$(v7unjudged); v7=${v7:-0}
# Orchestrator 2026-11-30: one line a minute while value7 tables wait for a verdict, to time alert -> start; its own file, since
# box-auto.log's last line is read by the SEEN / THROTTLED checks
[ "$v7" -gt 0 ] && echo "$(date -u +%FT%TZ) UNJUDGED $v7 box=$([ "$st" = running ] && echo up || echo down)" >> "$L/box-auto-unjudged.log"
if [ "$st" = stopped ] || [ "$st" = stopped_in_place ]; then
  if [ "$n" -ge 5 ]; then [ -e "$L/box-auto.since" ] || date +%s > "$L/box-auto.since"; else rm -f "$L/box-auto.since"; fi
  # local queue (Orchestrator 2026-11-29): >= 3 full one-NOT runs (one holds the lock, >= 2 wait) or load > 17 (> 3 runs past the 14 cores)
  # ponytail: process count and loadavg as proxies for "waiting on heavy.lock / a core"; BOX_Q forces it in --demo
  ld=${BOX_LOAD:-$(cut -d' ' -f1 /proc/loadavg)}
  q=${BOX_Q:-$( { [ "$(pgrep -fc "[o]nenot_sol_gen.py .*\.lean$")" -ge 3 ] || awk -v l="$ld" 'BEGIN{exit !(l > 17)}' || { held && awk -v l="$ld" 'BEGIN{exit !(l > 10)}'; }; } && echo 1 || echo 0)}   # owner 2026-11-29: lane / Research unit and load > 10
  if [ "$q" = 1 ]; then [ -e "$L/box-auto.qsince" ] || date +%s > "$L/box-auto.qsince"; else rm -f "$L/box-auto.qsince"; fi
  [ -e "$L/box-auto.qsince" ] && [ $(( now - $(cat "$L/box-auto.qsince") )) -ge 180 ] && { n="queue"; long=1; }
  [ "${long:-0}" = 1 ] || long=0; [ -e "$L/box-auto.since" ] && [ $(( now - $(cat "$L/box-auto.since") )) -ge 300 ] && long=1
  [ -n "$need" ] || [ "$n" = queue ] || [ "$n" -gt 12 ] || [ $long = 1 ] || [ "$v7" -ge 12 ] || exit 0
  [ "$n" != queue ] && [ "$n" -le 12 ] && [ $long = 0 ] && n="v7:$v7"
  [ -n "$need" ] && n="need"
  starts=0; while read -r ts what _; do [ "$what" = START ] && [ "$(ago "$ts")" -lt 3600 ] && starts=$((starts + 1)); done < <(cat "$L/box-auto.log" 2>/dev/null)
  [ $starts -ge 2 ] && exit 0   # no flapping: at most 2 starts an hour
  # desk paused ("Handing out new steps is paused", Master / Orchestrator 2026-11-30): the board loop writes the epoch it ends at
  # to board/deskhold.until; no START of any kind before it (stops and held units unaffected); logged once per hold
  dh=$(cat "$L/board/deskhold.until" 2>/dev/null); [ -z "$need" ] && [ -n "$dh" ] && [ "$dh" -gt "$now" ] 2>/dev/null && { tail -1 "$L/box-auto.log" 2>/dev/null | grep -q " DESKHOLD " || echo "$(date -u +%FT%TZ) DESKHOLD no start ($n): desk not handing out steps until $(date -u -d "@$dh" +%T)" >> "$L/box-auto.log"; exit 0; }
  [ -z "$need" ] && [ $thr = 1 ] && { tail -1 "$L/box-auto.log" 2>/dev/null | grep -q " THROTTLED " || echo "$(date -u +%FT%TZ) THROTTLED no start ($n): the desk refuses leases while our PRs wait for the check" >> "$L/box-auto.log"; exit 0; }
  # Harness2 2026-12-02: the start output was thrown away, so "Resource out of stock 'POP2-32C-128G'" (Scaleway cannot start a stopped-in-place
  # instance when the zone has no capacity: 125141 / 124076 asked at 02:50 / 03:01, nothing logged, box_wait gave up after 360 s) looked like "no
  # start". A failed start is logged once per streak (START-FAILED, journal too) and master/leases/box.nostock gets "<epoch> <message>" on every
  # failed try (removed on success); box_wait.sh gives up at once while it is < 120 s old instead of waiting 6 min.
  if out=$(scw instance server start "$id" zone="$zone" -w 2>&1); then rm -f "$L/box.nostock"; rm -f "$L/box-auto.since" "$L/box.down"; note START "$(case $n in need) echo "held unit(s) $need need the box (box.need)";; queue) echo "local heavy queue for 3 min";; v7:*) echo "${n#v7:} offerable value7 tables with no verdict (witness pre-pass)";; *) echo "$n covered offerable units on the board";; esac)"; rm -f "$L/box-auto.qsince"
  else
    msg=$(printf '%s' "$out" | tr '\n' ' ' | cut -c1-160); echo "$(date +%s) $msg" > "$L/box.nostock"
    tail -1 "$L/box-auto.log" 2>/dev/null | grep -q " START-FAILED " || { echo "$(date -u +%FT%TZ) START-FAILED ($n): $msg" >> "$L/box-auto.log"; echo "- $(date -u +%H:%M) UTC: BOX START FAILED (auto): $msg" >> "$L/box-journal.txt"; }
  fi
elif [ "$st" = running ]; then
  # hourly sweep of box scratch older than 24 h (Orchestrator 2026-11-29); rrun.sh --sweep never touches the clone, tools or venvs
  [ -z "${BOX_DEMO:-}" ] && [ -z "$(find "$L/box-sweep.stamp" -mmin -60 2>/dev/null)" ] && { touch "$L/box-sweep.stamp"; { date -u +%FT%TZ; "$T/rrun.sh" --sweep; } >> "$L/box-sweep.log" 2>&1; }
  # keep the box clone warm (Orchestrator 2026-11-30): rcompile.sh --warm at most every BOX_WARM_MIN (3) min, in the background
  [ -z "${BOX_DEMO:-}" ] && [ -z "$(find "$L/box.warm" -mmin -"${BOX_WARM_MIN:-3}" 2>/dev/null)" ] && { touch "$L/box.warm"; "$T/rcompile.sh" --warm >> "$L/box-warm.log" 2>&1 & }
  [ -z "${BOX_DEMO:-}" ] && fg_jobs && exit 0
  held && exit 0; research && exit 0   # owner 2026-11-29: never stop while a lane holds a unit or a Research session works
  box_slots && exit 0
  [ -n "$need" ] && exit 0   # a route still waits for the box (box.need < 15 min old)
  [ "$v7" -ge 12 ] && exit 0   # the witness pre-pass still has fresh tables: no stop (else stop / start flapping)
  last=$(grep -E " (rrun|rcompile) " "$L/remote-hours.log" 2>/dev/null | grep -v " true$" | tail -1 | cut -d' ' -f1)
  grep -E " (START|SEEN|STOP) " "$L/box-auto.log" 2>/dev/null | tail -1 | grep -q " STOP " && { echo "$(date -u +%FT%TZ) SEEN running after our STOP (started by hand): stop not before $idle min idle" >> "$L/box-auto.log"; exit 0; }   # Master 2026-11-29
  started=$(grep -E " (START|SEEN) " "$L/box-auto.log" 2>/dev/null | tail -1 | cut -d' ' -f1)
  [ -z "$started" ] && { echo "$(date -u +%FT%TZ) SEEN running (started by hand): stop not before $idle min idle" >> "$L/box-auto.log"; exit 0; }
  [ -n "$last" ] && [ "$(ago "$last")" -lt $((idle * 60)) ] && exit 0
  [ -n "$started" ] && [ "$(ago "$started")" -lt $((idle * 60)) ] && exit 0
  [ $thr = 1 ] && echo "$(date -u +%FT%TZ) THROTTLED stop after $idle idle min" >> "$L/box-auto.log"
  scw instance server stop "$id" zone="$zone" -w >/dev/null 2>&1 && note STOP "no remote job for $idle min$([ $thr = 1 ] && echo ", throttled by the check queue")"
fi
