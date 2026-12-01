#!/usr/bin/env bash
# Usage: grab.sh [interval_s]   (default 30)
# Reads desk/stats every interval; when a lane looks free and is not busy, asks desk/next for it
# (same query as tools/pnp.sh next --another [--hard]). On a lease: saves the raw JSON to leases/<id>.json,
# marks the lane busy (leases/busy-<lane>) and appends "LEASED <lane> <id> <path>" to leases/events.log.
# A busy lane is skipped until its busy file is removed (when the session says the step is finished).
# Every 10 min it also renews the lease of each busy lane, so a step survives a session that stops beating;
# it stops renewing a lease (and logs BEAT-END) once the desk refuses the beat (released, submitted, expired);
# BEAT-WITHDRAWN when that 410 says withdrawn: true (the unit was settled or stood down: do NOT submit it).
# When desk/next has nothing (gap null) it waits the retry_after_s the answer names (1..3600 s) before asking again.
#
# grab.sh --unit <id> [--proof] <lane|research>   (Master only; one shot, works beside a running collector)
#   leases that exact unit (desk/next &gap=<id>, as `pnp.sh next --unit`; with --proof, &have=proof as
#   `pnp.sh next --proof-of`: only with a checked proof in hand, passes even if another agent holds it, except one
#   that took it under 30 min ago). Writes leases/<id>.json and busy-<lane>, logs LEASED; the collector beats it.
#   No auto-release filter: Master chose this unit. Exit 4 = not leased (the desk's reason is printed).
#
# grab.sh --next <lane|researchN> [--kind prove|refute|search|cut|value] [--level warmup|solid|hard|open]
#   (Master only; one shot) leases the desk's next unit (desk/next &another=1 + filters) into that slot: writes
#   leases/<id>.json and busy-<slot>, logs LEASED. Nothing offered: logs EMPTY with retry_after_s, exit 5 (the caller
#   waits that long). A unit we already hold: UNIT-HELD, exit 6, never released. No auto-release filter, except
#   --skip-false-siblings: a RepSizeAtMost unit that `rep_lower_gen.py --is-false` shows false (counting, read-once DP,
#   or the generated Lean compiling; any doubt keeps it) is
#   released (other), logged SKIPPED-FALSE, its negation written to backup-proofs/refutes/<id>.lean; up to 5 asks, exit 7.
#   --skip-families: a unit whose title matches the regex SKIP_FAMILIES (default "One-a-side promise") is released (other),
#   logged SKIPPED-FAMILY, and the desk asked again (same 5 asks, exit 7).
DESK=${DESK:-https://pequalnp.com/desk}
OUT=$(dirname "$(readlink -f "$0")")/leases; mkdir -p "$OUT"
LOG="$OUT/events.log"; touch "$LOG"
# AUTO-PARKED (Orchestrator 2026-11-28: one-NOT positives released after autosolve rc 2/3/6 were merged by others within the
# hour): a "saves nothing" positive whose auto log shows a witness goes to the first free busy-park1..4 (beaten like any
# busy file, listed in parked.txt; Master releases it after 2 h) instead of a release, while capacity keeps >= 3 slots free
park_try() { # <leases dir> <slot> <id> <rc>: 0 = parked; AUTO_PARK=1 to park (default 0 since 2026-11-28 20:18: remote box off)
  [ "${AUTO_PARK:-0}" = 1 ] || return 1
  case $4 in 2|3|6) ;; *) return 1;; esac
  grep -q '"title": "At fan-in two, one NOT gate saves nothing on edges' "$1/$3.json" 2>/dev/null || return 1
  grep -qE 'lsg 15 True|onenot liveg <= 14: [0-9]' "$1/auto-$3.log" 2>/dev/null || return 1
  ( flock 7; cap=$(cat "$1/capacity" 2>/dev/null || echo 0); held=$(cat "$1"/busy-* 2>/dev/null | grep -c .)
    [ $((cap - held)) -ge 3 ] || exit 1
    for n in 1 2 3 4; do [ -s "$1/busy-park$n" ] && continue
      echo "$3" > "$1/busy-park$n"; rm -f "$1/busy-$2"; echo "$3 $(date -u +%FT%TZ) rc=$4" >> "$1/parked.txt"
      echo "$(date -u +%H:%M:%S) AUTO-PARKED park$n $3 (from $2, rc=$4)" >> "$1/events.log"; exit 0; done; exit 1
  ) 7>"$1/manager.lock"
}
export -f park_try
# never auto-released (Orchestrator 2026-11-28: L-lib-1497 released from auto3 with no lane free, then Volkopat's #63038):
# an L-lib / L-pcx unit on an auto slot waits there until a NORMAL_LANES lane frees (AUTO-HANDOFF); release only by release.sh
keep_unit() { [[ "$1" =~ ^L-(lib|pcx)- ]]; }
# two-lit units released at rc 2 after 120 s were proved by others within the hour (14 in one hour): one retry at 600 s
two_lit() { grep -q '"title": "The two-lit function' "$1" 2>/dev/null; }
# AUTO-HOLD out of the auto slot (Orchestrator 2026-11-28: 3 of 12 auto slots sat on held L-lib / L-pcx units during a burst):
# the unit moves to the first free busy-hold1..4 (beaten, counted in capacity, not an auto slot); the beat hands it to a free lane
hold_move() { # <leases dir> <slot> <id>: 0 = moved (caller holds manager.lock)
  local n; for n in 1 2 3 4; do [ -s "$1/busy-hold$n" ] && continue
    echo "$3" > "$1/busy-hold$n"; rm -f "$1/busy-$2"; echo "$(date -u +%H:%M:%S) AUTO-HOLD $2 hold$n $3 (slot freed)" >> "$1/events.log"; return 0; done
  return 1; }
recent_oot() { # <verdicts.txt> <id>: 0 when its verdict is out_of_time, stamped @epoch by release.sh under 24 h ago (Orchestrator 2026-11-29:
  # Master hand-released 5 re-offers a lane had released out_of_time that day); unstamped (older) verdicts: 1, today's behaviour
  local t; t=$(awk -v i="$2" '$1==i && $2=="out_of_time" {for (k=3;k<=NF;k++) if ($k ~ /^@[0-9]+$/) print substr($k,2)}' "$1" 2>/dev/null | tail -1)
  [ -n "$t" ] && [ $(( $(date +%s) - t )) -lt 86400 ]; }
lean_refute() { # <leases dir> <id>: 0 when refutable.sh writes its negation and it compiles on the box (no error, <= 12 min, 14G; 4x6 k = 11 sharded: ~9 min)
  # 1 at once when box.up is missing or > 3 min old, and the whole compile is bounded by REFUTE_COMPILE_S (840 s) (Orchestrator 2026-11-29:
  # 72535 / 72539 sat 27 min in rcompile until AUTO-ORPHAN released them "other"); the rcompile line goes to the unit's auto log
  local t=${REFUTE_TOOLS:-$1/../../fleet-tools} r=$1/../backup-proofs/refutes/$2.lean out rc; mkdir -p "$(dirname "$r")"
  [ -n "$(find "$1/box.up" -mmin -3 2>/dev/null)" ] || { echo "lean_refute: box down, no compile" >> "$1/auto-$2.log"; return 1; }
  "$t/refutable.sh" "$1/$2.json" "$r" >/dev/null 2>&1 || return 1
  out=$(timeout "${REFUTE_COMPILE_S:-840}" "$t/rcompile.sh" -m 14G -p 1 -t 12m "$r" 2>&1); rc=$?
  echo "lean_refute: rcompile rc=$rc $(echo "$out" | tail -1)" >> "$1/auto-$2.log"
  echo "$out" | grep -qE " rc=0 .*errors=0$"; }
open_lanes() { # <leases dir> <lanes>: the lanes a unit may move to; none while <leases dir>/lanes.closed exists (Orchestrator
  # 2026-11-29: Master's lanes_closed.sh keeps empty busy-normal* files, and AUTO-HANDOFF took them for free lanes: 57754 at 11:59)
  [ -e "$1/lanes.closed" ] || echo "$2"; }
held_expired() { # <leases dir> <busy-holdN file>: lanes closed and held > HOLD_CLOSED_MIN (60) min with no BAIL (Orchestrator 2026-11-29)
  [ -e "$1/lanes.closed" ] && [ -n "$(find "$2" -mmin +"${HOLD_CLOSED_MIN:-60}" 2>/dev/null)" ]; }
export -f keep_unit two_lit hold_move recent_oot lean_refute open_lanes
if [ "${1:-}" = --closed-demo ]; then   # self-check of open_lanes
  d=$(mktemp -d); ok=1; [ "$(open_lanes "$d" "normal normal2")" = "normal normal2" ] || ok=0
  echo L-lib-1 > "$d/busy-hold1"; touch -d "-2 hours" "$d/busy-hold1"; held_expired "$d" "$d/busy-hold1" && ok=0   # lanes open: kept
  touch "$d/lanes.closed"; [ -z "$(open_lanes "$d" "normal normal2")" ] || ok=0
  held_expired "$d" "$d/busy-hold1" || ok=0; touch "$d/busy-hold1"; held_expired "$d" "$d/busy-hold1" && ok=0   # closed: > 60 min released, fresh kept
  rm -rf "$d"; [ $ok = 1 ] && { echo "closed demo ok"; exit 0; }; echo "closed demo FAILED"; exit 1
fi
if [ "${1:-}" = --refute-demo ]; then   # self-check of lean_refute with fake tools
  d=$(mktemp -d); mkdir -p "$d/leases" "$d/tools"; echo "{}" > "$d/leases/U-1.json"; echo "{}" > "$d/leases/U-2.json"
  printf '#!/bin/sh\ncase $1 in *U-2*) exit 1;; esac; echo x > "$2"\n' > "$d/tools/refutable.sh"
  printf '#!/bin/sh\nfor f; do :; done; echo "$(basename $f) rc=${FAKE_RC:-0} peak_kb=1 errors=0"\n' > "$d/tools/rcompile.sh"; chmod +x "$d"/tools/*
  touch "$d/leases/box.up"; ok=1; REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-1 || ok=0; REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-2 && ok=0
  FAKE_RC=137 REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-1 && ok=0
  printf '#!/bin/sh\nsleep 30\n' > "$d/tools/rcompile.sh"; t0=$(date +%s)   # a hung compile: cut at REFUTE_COMPILE_S
  REFUTE_COMPILE_S=2 REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-1 && ok=0; [ $(( $(date +%s) - t0 )) -le 5 ] || ok=0
  rm -f "$d/backup-proofs/refutes/U-1.lean"; touch -d "-5 min" "$d/leases/box.up"; t0=$(date +%s)   # box down: no refutable.sh, no rcompile
  REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-1 && ok=0; [ $(( $(date +%s) - t0 )) -le 1 ] && [ ! -e "$d/backup-proofs/refutes/U-1.lean" ] || ok=0
  rm -f "$d/leases/box.up"; REFUTE_TOOLS=$d/tools lean_refute "$d/leases" U-1 && ok=0; grep -q "box down" "$d/leases/auto-U-1.log" || ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "refute demo ok"; exit 0; }; echo "refute demo FAILED"; exit 1
fi
if [ "${1:-}" = --oot-demo ]; then   # self-check of recent_oot
  v=$(mktemp); now=$(date +%s); printf 'L-a out_of_time @%s\nL-b out_of_time @%s\nL-c out_of_time\nL-d other @%s\nL-e missing_lemma L-x\n' $((now-3600)) $((now-90000)) $now > "$v"
  recent_oot "$v" L-a && ! recent_oot "$v" L-b && ! recent_oot "$v" L-c && ! recent_oot "$v" L-d && ! recent_oot "$v" L-e && ! recent_oot "$v" L-z \
    && echo "oot demo ok"; rc=$?; rm -f "$v"; exit $rc
fi
if [ "${1:-}" = --keep-demo ]; then   # self-check of the two rules above
  d=$(mktemp -d); echo '{"gap": {"title": "The two-lit function of the graph H on 6 points ..."}}' > "$d/a.json"; echo '{"gap": {"title": "Table 2: x"}}' > "$d/b.json"
  ok=1; keep_unit L-lib-1497 && keep_unit L-pcx-474 || ok=0; keep_unit L-meta-1 && ok=0; keep_unit L-library-1 && ok=0
  two_lit "$d/a.json" || ok=0; two_lit "$d/b.json" && ok=0
  for k in 1 2 3 4 5; do echo "L-lib-$k" > "$d/busy-auto$k"; hold_move "$d" "auto$k" "L-lib-$k" || [ $k = 5 ] || ok=0; done
  [ "$(cat "$d/busy-hold4")" = L-lib-4 ] && [ ! -e "$d/busy-auto1" ] && [ -s "$d/busy-auto5" ] && [ "$(grep -c "AUTO-HOLD" "$d/events.log")" = 4 ] || ok=0
  rm -rf "$d"
  [ $ok = 1 ] && { echo "keep demo ok"; exit 0; }; echo "keep demo FAILED"; exit 1
fi
if [ "${1:-}" = --park-demo ]; then   # self-check on a fake leases dir
  export AUTO_PARK=1
  d=$(mktemp -d); t='{"gap": {"title": "At fan-in two, one NOT gate saves nothing on edges (x)"}}'
  for k in 1 2 3 4 5 6; do echo "$t" > "$d/L-meta-$k.json"; echo "triage: lsg 15 True, 14 False" > "$d/auto-L-meta-$k.log"; echo "L-meta-$k" > "$d/busy-auto$k"; done
  echo 12 > "$d/capacity"; echo "triage: lsg 15 False" > "$d/auto-L-meta-6.log"
  ok=1; park_try "$d" auto1 L-meta-1 3 && [ "$(cat "$d/busy-park1")" = L-meta-1 ] && [ ! -e "$d/busy-auto1" ] || ok=0
  park_try "$d" auto6 L-meta-6 3 && ok=0                     # no witness in the log
  park_try "$d" auto2 L-meta-2 1 && ok=0                     # rc 1: not parked
  park_try "$d" auto2 L-meta-2 6 && park_try "$d" auto3 L-meta-3 2 || ok=0   # 6 held of 12: still parks
  echo L-x > "$d/busy-n1"; echo L-y > "$d/busy-n2"; echo L-z > "$d/busy-n3"   # 9 held of 12: 3 free, parks the 4th
  park_try "$d" auto4 L-meta-4 2 || ok=0
  echo L-w > "$d/busy-n4"; park_try "$d" auto5 L-meta-5 2 && ok=0   # 4 parks in use (and 10 of 12 held)
  [ "$(grep -c AUTO-PARKED "$d/events.log")" = 4 ] && [ "$(wc -l < "$d/parked.txt")" = 4 ] || ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "park demo ok"; exit 0; }; echo "park demo FAILED"; exit 1
fi
H=TheoN70
NORMAL_LANES=${NORMAL_LANES:-normal normal2 normal3 normal4 hard normal5 normal6}   # The owner 2026-11-25 18:40: Hard takes ordinary steps
# AUTO_LANES (Orchestrator 2026-11-27, e.g. "auto1 auto2 auto3 auto4 auto5 auto6 auto7"): slots with no session; their
# unit goes to autosolve only and is released at once when it fails. Never more held units than the desk's `capacity`.
AUTO_LANES=${AUTO_LANES:-}
export SLOTS_RANGE=${SLOTS_RANGE:-0-13}   # autosolve runs (and lanes): all 14 cores; SLOTS_RANGE=0-7 when a Research session holds 8-13
log() { echo "$(date -u +%H:%M:%S) $*" >> "$LOG"; }
# After each LEASED: fleet-tools/autosolve.sh in the background (AUTO=0 to stop). Logs AUTO-START, then AUTO-SUBMITTED
# (PR sent, lease released by submit, busy file removed: the slot is free) or AUTO-FAIL rc=1|2|3 (unit left to its lane).
auto() { # $1 = lane, $2 = id
  # the desk's capacity, from every lease answer (12 on 2026-11-27, "grows as your proofs are checked")
  python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])).get("capacity"); print(int(c)) if type(c) is int and 0 < c < 1000 else sys.exit(1)' \
    "$OUT/$2.json" > "$OUT/.cap" 2>/dev/null && mv "$OUT/.cap" "$OUT/capacity"
  [ "${AUTO:-1}" = 0 ] && return
  # on AUTO-FAIL: an AUTO_LANES slot always releases; a NORMAL_LANES lane releases an open/hard unit (no LLM time on
  # it, Orchestrator 2026-11-27: L-meta-10009 open blocked a lane 30 min); any other slot (research...) keeps it
  local mode=keep
  case " $NORMAL_LANES " in *" $1 "*) mode=normal;; esac
  case " $AUTO_LANES " in *" $1 "*) mode=auto;; esac
  case "$1" in auto[0-9]*) mode=auto;; esac   # a one-shot --unit / --next call has no AUTO_LANES env (Master 2026-11-28: 6 auto slots sat on failed units)
  log "AUTO-START $1 $2"
  [ "$mode" != keep ] && recent_oot "$(dirname "$OUT")/verdicts.txt" "$2" && log "RECENT-OOT $1 $2 (released out_of_time < 24 h ago: autosolve only, released on failure, no BAIL)"
  # setsid: survives the end of a --unit / --next call; fds 8 and 9 closed so the locks stay with the collector
  setsid bash -c 'o=$1 l=$2 i=$3 mode=$4 desk=$5 normal=$6
    lg() { echo "$(date -u +%H:%M:%S) $*" >> "$o/events.log"; }
    t0=$SECONDS; "$o/../../fleet-tools/autosolve.sh" "$o/$i.json" > "$o/auto-$i.log" 2>&1; rc=$?
    # retry only after a short first run: signed k >= 14 already gets AUTOSOLVE_S=600 in autosolve (Harness4, 37421d7)
    if [ $rc = 2 ] && [ "$mode" = auto ] && [ $((SECONDS - t0)) -lt 300 ] && two_lit "$o/$i.json" && [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ]; then
      lg "AUTO-RETRY $l $i (two-lit rc=2, AUTOSOLVE_S=600)"
      AUTOSOLVE_S=600 "$o/../../fleet-tools/autosolve.sh" "$o/$i.json" >> "$o/auto-$i.log" 2>&1; rc=$?; fi
    if [ $rc = 0 ]; then [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ] && rm -f "$o/busy-$l"; lg "AUTO-SUBMITTED $l $i"; exit; fi
    lg "AUTO-FAIL $l $i rc=$rc (log leases/auto-$i.log)"
    # a PR already opened (pnp.sh submit printed its URL) = submitted: never release it (Orchestrator 2026-11-29: 8 side units with open
    # PRs were released `other` after a 429 on the post-PR desk call); the slot is freed, the desk call is grab.sh --submitted
    pu=$(grep -oE "github.com/open-goat/pequalnp-proofs/pull/[0-9]+" "$o/auto-$i.log" 2>/dev/null | tail -1)
    if [ -n "$pu" ]; then [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ] && rm -f "$o/busy-$l"
      lg "AUTO-SUBMITTED $l $i (PR ${pu##*/} open, rc=$rc after it: no release; bash master/grab.sh --submitted $i if the desk call failed)"; exit; fi
    # rc 4 (false at the bound): its Lean negation when a generator covers it, beside the release (not delaying it)
    # rc 4 with "REFUTED-LEAN" in the auto log (a compiled refutation already written): log it, no refutable.sh over it
    [ $rc = 4 ] && grep -q "^REFUTED-LEAN" "$o/auto-$i.log" && lg "REFUTED-LEAN $l $i (twin proof compiled: backup-proofs/refutes/$i.lean)"
    [ $rc = 4 ] && ! grep -qE "^REFUTED-LEAN|its .an. twin" "$o/auto-$i.log" && {   # a false Side "no" unit: no file (its proof would be of a false statement) r=$o/../backup-proofs/refutes; mkdir -p "$r" && "$o/../../fleet-tools/refutable.sh" "$o/$i.json" "$r/$i.lean" &&
      lg "REFUTABLE $l $i (negation in backup-proofs/refutes/$i.lean, not compiled)"; } &
    read -r lease lvl < <(python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); print(d[\"lease\"][\"id\"], ((d[\"lease\"].get(\"terms\") or {}).get(\"level\") or d[\"gap\"].get(\"level\") or \"-\"))" "$o/$i.json")
    # rc 8 (liverep / livetl none, one method): released out_of_time on any lane or auto slot, no lane time, no verdict (Master 2026-11-28:
    # 53452, 54124, 53496 released by hand); a second method is needed only before a false verdict / refutation
    if [ $rc = 8 ] && [ "$mode" != keep ] && [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ]; then   # rc 8: liverep / livetl none, one method
      tool=$(grep -oE "UNSAT .live[a-z]*" "$o/auto-$i.log" | head -1 | cut -c8-)
      # second method (Orchestrator 2026-11-29): the Lean negation compiled on the box (refutable.sh + rcompile, ~2 min) = statement_seems_false
      if lean_refute "$o" "$i"; then
        [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$desk/release?lease=$lease&reason=statement_seems_false" >/dev/null 2>&1
        rm -f "$o/busy-$l"; lg "REFUTED-LEAN $l $i (${tool:-?} none at k + backup-proofs/refutes/$i.lean compiled on the box)"
        lg "AUTO-RELEASED $l $i statement_seems_false (${tool:-?} none at k + Lean negation compiled; level $lvl, rc=8)"
        # the refute twin (id + 1) by name with --proof into this slot (Master / Orchestrator 2026-11-29); its autosolve proves it
        # (Side "no" branch: side_refute), checks and submits. Refused by the desk: UNIT-REFUSED logged by --unit. AUTO_TWIN=0 to stop.
        tw=${i%-*}-$(( ${i##*-} + 1 ))
        [ "${AUTO_TWIN:-1}" = 1 ] && bash "$o/../grab.sh" --unit "$tw" --proof "$l" >/dev/null 2>&1 && lg "TWIN $l $tw (refute twin of $i, --proof)"
        exit; fi
      [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$desk/release?lease=$lease&reason=out_of_time" >/dev/null 2>&1
      rm -f "$o/busy-$l"; lg "AUTO-RELEASED $l $i out_of_time (${tool:-?} none at k, one method; level $lvl, rc=8)"
      lg "REFUTABLE-1 $l $i (${tool:-?} none at k, one method: a second method is due before any refutation)"; exit; fi
    # one-NOT positive / its negation, rc 2 or 3: out_of_time on any slot, never a lane (Orchestrator 2026-11-29: 7 handoffs, 0 PRs)
    if { [ $rc = 2 ] || [ $rc = 3 ]; } && [ "$mode" != keep ] && [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ] && \
       grep -qE "\"title\": \"(At fan-in two, one NOT gate saves nothing on edges|It is false that: Can one NOT gate shorten edge detection)" "$o/$i.json"; then
      why=$(grep -oE "onenot gate: M >= 16|triage: lsg 15 [A-Za-z]+, 14 [A-Za-z]+, 13 [A-Za-z]+|onenot liveg <= 14: [a-z0-9]+|onenot_(sol|cs8)_gen rc=[0-9]+|onenot16_gen M=1[56] fit rc=[0-9]+" "$o/auto-$i.log" | tail -2 | tr "\n" " ")
      [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$desk/release?lease=$lease&reason=out_of_time" >/dev/null 2>&1
      rm -f "$o/busy-$l"; lg "AUTO-RELEASED $l $i out_of_time (one-NOT out of reach: ${why:-?}rc=$rc)"; exit; fi
    # re-offer of a unit released out_of_time < 24 h ago: autosolve ran (a generator may be new since), never a lane (Orchestrator 2026-11-29)
    if [ "$mode" != keep ] && [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ] && recent_oot "$o/../verdicts.txt" "$i"; then
      why=other; [ $rc = 4 ] && why=statement_seems_false
      [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$desk/release?lease=$lease&reason=$why" >/dev/null 2>&1
      rm -f "$o/busy-$l"; lg "AUTO-RELEASED $l $i $why (recent out_of_time, level $lvl, rc=$rc)"; exit; fi
    [ "$mode" = auto ] || { [ "$mode" = normal ] && { [ "$lvl" = open ] || [ "$lvl" = hard ]; }; } || exit
    [ "$(cat "$o/busy-$l" 2>/dev/null)" = "$i" ] || exit   # Master already moved it on
    # rc 2 or 3 (nothing found in 2 min, or a family autosolve does not know) on an auto slot: a free NORMAL_LANES lane
    # takes it (30 min, Master BAILs on the LEASED line) instead of a release (Orchestrator 2026-11-27: L-meta-20213,
    # 65 pts, released with 3 lanes free)
    if [ "$mode" = auto ] && { [ $rc = 2 ] || [ $rc = 3 ]; }; then
      exec 8>"$o/manager.lock"; flock 8
      for n in $(open_lanes "$o" "$normal"); do [ -s "$o/busy-$n" ] && continue
        echo "$i" > "$o/busy-$n"; rm -f "$o/busy-$l"; lg "AUTO-HANDOFF $l $n $i (rc=$rc)"; lg "LEASED $n $i $o/$i.json"; exit; done
      exec 8>&-
      keep_unit "$i" && { hold_move "$o" "$l" "$i" || lg "AUTO-HOLD $l $i (rc=$rc, no lane free, no hold slot free: waits in $l)"; exit; }
    fi
    park_try "$o" "$l" "$i" "$rc" && exit   # one-NOT positive with a witness: parked, not released
    why=other; [ $rc = 4 ] && why=statement_seems_false   # rc 4: circsat UNSAT, no circuit within the bound
    [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$desk/release?lease=$lease&reason=$why" >/dev/null 2>&1
    rm -f "$o/busy-$l"; lg "AUTO-RELEASED $l $i $why (level $lvl, rc=$rc)"
    # a Side "no" unit shown false names its "an" twin (id - 1), which a circuit proves: lease it into this slot (AUTO_TWIN=0 to stop)
    an=$(grep -oE "its .an. twin L-[a-z]+-[0-9]+ holds" "$o/auto-$i.log" 2>/dev/null | grep -oE "L-[a-z]+-[0-9]+" | head -1)
    [ -n "$an" ] && [ "${AUTO_TWIN:-1}" = 1 ] && bash "$o/../grab.sh" --unit "$an" "$l" >/dev/null 2>&1 && lg "TWIN $l $an (the an twin of $i)"' _ "$OUT" "$1" "$2" "$mode" "$DESK" "$NORMAL_LANES" 9>&- 8>&- </dev/null >/dev/null 2>&1 &
}
# Another handle's open PR on the unit, or on its positive twin (id - 1) for a negation: we cannot submit it (Scout
# 2026-11-29: 3 of 4 closed two-lit PRs came through --unit, which skipped this screen). $1 = id, $2 = lease JSON.
pr_open() { [ "$(gh pr list -R open-goat/pequalnp-proofs --state open --search "$1 in:title" --json title,author --jq "[.[]|select(.title==\"$1\" and .author.login!=\"$H\")]|length" 2>/dev/null)" -gt 0 ] 2>/dev/null; }
taken() { pr_open "$1" && return 0
  python3 -I -c 'import json,sys; t=json.load(open(sys.argv[1]))["gap"]["title"]; sys.exit(0 if t.startswith(("False:","It is false that")) else 1)' "$2" 2>/dev/null && pr_open "${1%-*}-$(( ${1##*-} - 1 ))"; }
# title matches SKIP_FAMILIES (default One-a-side promise; empty = none): every lease path hands it back (Orchestrator 2026-11-29)
# title regex, or the statement shape of a listed family (fleet-tools/skip_shape.py; Orchestrator 2026-11-29: renamed titles escaped)
fam() { [ -n "${SKIP_FAMILIES-One-a-side promise}" ] && python3 -I "$(dirname "$OUT")/../fleet-tools/skip_shape.py" "$1" "${SKIP_FAMILIES-One-a-side promise}" 2>/dev/null; }
if [ "${1:-}" = --fam-demo ]; then
  d=$(mktemp -d); echo '{"gap":{"title":"Can one NOT gate shorten edge detection on G"}}' > "$d/e.json"; echo '{"gap":{"title":"One-a-side promise x"}}' > "$d/o.json"; echo '{"gap":{"title":"x"}}' > "$d/x.json"; ok=1
  SKIP_FAMILIES='One-a-side promise|Can one NOT gate shorten edge detection' fam "$d/e.json" || ok=0; fam "$d/o.json" || ok=0; fam "$d/x.json" && ok=0; SKIP_FAMILIES= fam "$d/o.json" && ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "fam demo ok"; exit 0; }; echo "fam demo FAILED"; exit 1
fi
if [ "${1:-}" = --pr-demo ]; then   # fake gh: an open PR by someone else on L-meta-11 only
  d=$(mktemp -d); printf '#!/bin/sh
case "$*" in *"L-meta-11 in:title"*) echo 1;; *) echo 0;; esac
' > "$d/gh"; chmod +x "$d/gh"; PATH="$d:$PATH"
  echo '{"gap":{"title":"False: x"}}' > "$d/n.json"; echo '{"gap":{"title":"x"}}' > "$d/p.json"; ok=1
  taken L-meta-11 "$d/p.json" || ok=0; taken L-meta-12 "$d/n.json" || ok=0; taken L-meta-12 "$d/p.json" && ok=0; taken L-meta-13 "$d/n.json" && ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "pr demo ok"; exit 0; }; echo "pr demo FAILED"; exit 1
fi
if [ "${1:-}" = --submitted ]; then   # <id>...: the desk call pnp.sh submit makes after the PR (release reason=submitted), for a unit
  # whose PR is open but whose call failed (Orchestrator 2026-11-29: 8 side units got 429 after their PR, were released `other`).
  # Only with an open TheoN70 PR titled <id>; retries a 429 after 5, 15, 45 s; then empties the unit's busy file. Master runs it.
  shift; rc=0
  for id in "$@"; do
    pr=$(gh pr list --repo open-goat/pequalnp-proofs --author "$H" --search "$id in:title" --state open --json number,title --jq ".[] | select(.title==\"$id\") | .number" 2>/dev/null | head -1)
    [ -n "$pr" ] || { echo "$id: no open PR by $H: not marked submitted" >&2; rc=1; continue; }
    lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$OUT/$id.json" 2>/dev/null)
    [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] || { echo "$id: no lease id in $OUT/$id.json" >&2; rc=1; continue; }
    code=; for w in 0 5 15 45; do sleep $w; code=$(curl -sS -o /dev/null -w '%{http_code}' --max-time 20 -X POST "$DESK/release?lease=$lease&reason=submitted" 2>/dev/null)
      [ "$code" = 429 ] || break; done
    if [[ "$code" == 2* ]]; then log "SUBMITTED $id PR #$pr (release reason=submitted redone, --submitted)"; echo "$id: PR #$pr linked (http $code)"
      for b in "$OUT"/busy-*; do [ "$(cat "$b" 2>/dev/null)" = "$id" ] && rm -f "$b"; done
    else echo "$id: desk answered http $code" >&2; rc=1; fi
  done; exit $rc
fi
if [ "${1:-}" = --unit ]; then
  id=${2:-}; shift 2 2>/dev/null; q="&gap=$id"; how=unit
  [ "${1:-}" = --proof ] && { q="$q&have=proof"; how=proof; shift; }
  lane=${1:-}
  [[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] && [[ "$lane" =~ ^[a-z0-9]+$ ]] || { echo "usage: grab.sh --unit <L-xxx-N> [--proof] <lane|research>" >&2; exit 1; }
  [ -s "$OUT/busy-$lane" ] && { echo "busy-$lane already holds $(cat "$OUT/busy-$lane")" >&2; exit 1; }
  exec 8>"$OUT/manager.lock"; flock 8
  f="$OUT/.unit.json"
  curl -sS --max-time 20 "$DESK/next?handle=$H&another=1&value=1&model=${PNP_MODEL:-claude-sonnet-5-5}$q" > "$f" 2>/dev/null || { echo "desk unreachable" >&2; exit 1; }
  got=$(python3 -I -c 'import json,re,sys; g=json.load(open(sys.argv[1])).get("gap"); print(g["id"] if isinstance(g,dict) and re.fullmatch(r"L-[a-z]+-\d+", str(g.get("id",""))) else "")' "$f" 2>/dev/null)
  if [ "$got" != "$id" ]; then
    if [ -n "$got" ] && grep -qxF "$got" "$OUT"/busy-* 2>/dev/null; then  # a unit we already hold: never release it
      log "UNIT-HELD $lane $got (asked $id)"
    elif [ -n "$got" ]; then  # the desk answered another unit: never keep it
      lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$f" 2>/dev/null)
      curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1; log "RELEASED $lane $got other (asked $id)"
    fi
    why=$(python3 -I -c 'import json,re,sys; d=json.load(open(sys.argv[1])); print(re.sub(r"[^ -~]"," ",str(d.get("note") or d.get("error") or "no reason given"))[:300])' "$f" 2>/dev/null)
    log "UNIT-REFUSED $lane $id ($how): $why"; echo "not leased: $id: $why" >&2; exit 4
  fi
  if taken "$id" "$f"; then
    lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$f" 2>/dev/null)
    curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
    log "RELEASED $lane $id other (open PR by another handle, --unit)"; echo "$id: another handle's PR is open: released" >&2; exit 4
  fi
  if fam "$f"; then
    lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$f" 2>/dev/null)
    curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
    log "SKIPPED-FAMILY $lane $id other (title matches SKIP_FAMILIES, --unit)"; echo "$id: family in SKIP_FAMILIES: released" >&2; exit 4
  fi
  mv "$f" "$OUT/$id.json"; echo "$id" > "$OUT/busy-$lane"
  log "LEASED $lane $id $OUT/$id.json (Master, --unit $how)"; auto "$lane" "$id"
  echo "leased $id for $lane: $OUT/$id.json"; pgrep -f "master/grab.sh (--restart )?[0-9]" >/dev/null || echo "collector not running: start it (bash master/grab.sh 15) so the lease is beaten" >&2
  exit 0
fi
if [ "${1:-}" = --next ]; then
  lane=${2:-}; shift 2 2>/dev/null; q=""; skip=0; skipfam=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --kind) [[ "${2:-}" =~ ^(prove|refute|search|cut|value)$ ]] || { echo "--kind prove|refute|search|cut|value" >&2; exit 1; }; q="$q&kind=$2"; shift 2 ;;
      --level) [[ "${2:-}" =~ ^(warmup|solid|hard|open)$ ]] || { echo "--level warmup|solid|hard|open" >&2; exit 1; }; q="$q&level=$2"; shift 2 ;;
      --skip-false-siblings) skip=1; shift ;;
      --skip-families) skipfam=1; shift ;;
      *) echo "usage: grab.sh --next <lane|researchN> [--kind K] [--level L] [--skip-false-siblings] [--skip-families]" >&2; exit 1 ;;
    esac
  done
  [[ "$lane" =~ ^[a-z0-9]+$ ]] || { echo "usage: grab.sh --next <lane|researchN> [--kind K] [--level L]" >&2; exit 1; }
  [ -s "$OUT/busy-$lane" ] && { echo "busy-$lane already holds $(cat "$OUT/busy-$lane")" >&2; exit 1; }
  exec 8>"$OUT/manager.lock"; flock 8
  f="$OUT/.next.json"; here=$(dirname "$(readlink -f "$0")")
  for attempt in 1 2 3 4 5; do  # with --skip-false-siblings: up to 5 asks, each false sibling handed back at once
    curl -sS --max-time 20 "$DESK/next?handle=$H&another=1&model=${PNP_MODEL:-claude-sonnet-5-5}$q" > "$f" 2>/dev/null || { echo "desk unreachable" >&2; exit 1; }
    read -r got retry_s <<< "$(python3 -I -c 'import json,re,sys; d=json.load(open(sys.argv[1])); g=d.get("gap"); ok=isinstance(g,dict) and re.fullmatch(r"L-[a-z]+-\d+", str(g.get("id",""))); w=d.get("retry_after_s"); print(g["id"] if ok else "-", w if type(w) is int and 1 <= w <= 3600 else 300)' "$f" 2>/dev/null)"
    if [ "${got:--}" = - ]; then  # nothing offered: say when to ask again (the caller waits, this is one shot)
      log "EMPTY $lane retry_after_s=$retry_s ($q)"; echo "nothing offered; ask again in $retry_s s" >&2; exit 5
    fi
    if grep -qxF "$got" "$OUT"/busy-* 2>/dev/null; then  # a unit we already hold: never release it
      log "UNIT-HELD $lane $got (--next)"; echo "desk answered $got, already held: nothing new" >&2; exit 6
    fi
    lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$f" 2>/dev/null)
    if taken "$got" "$f"; then   # another handle's PR already open: hand back, ask again
      curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
      log "RELEASED $lane $got other (open PR by another handle, --next)"
      [ $attempt = 5 ] && { echo "5 taken units in a row: try again later" >&2; exit 7; }; continue
    fi
    # --skip-families: a unit whose title matches SKIP_FAMILIES (the owner, 2026-11-26: One-a-side is never worth it)
    if fam "$f"; then
      curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
      log "SKIPPED-FAMILY $lane $got other (title matches SKIP_FAMILIES)"; echo "skipped family unit $got" >&2
      [ $attempt = 5 ] && { echo "5 skipped units in a row: try again later" >&2; exit 7; }
      continue
    fi
    # A RepSizeAtMost sibling that rep_lower_gen.py --is-false shows false (not just k <= |R|: 541059:8 is true): keep the
    # negation's Lean (not compiled) for a refute unit, hand the unit back (other), ask again.
    [ $skip = 1 ] && mkdir -p "$here/backup-proofs/refutes" && \
      python3 -I "$here/../fleet-tools/rep_lower_gen.py" --is-false "$f" -o "$here/backup-proofs/refutes/$got.lean" 2>/dev/null || break
    curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
    log "SKIPPED-FALSE $lane $got other (shown false; negation in backup-proofs/refutes/$got.lean)"
    echo "skipped false sibling $got" >&2
    [ $attempt = 5 ] && { echo "5 skipped units in a row: try again later" >&2; exit 7; }
  done
  mv "$f" "$OUT/$got.json"; echo "$got" > "$OUT/busy-$lane"
  log "LEASED $lane $got $OUT/$got.json (Master, --next$q)"; auto "$lane" "$got"
  echo "leased $got for $lane: $OUT/$got.json"; pgrep -f "master/grab.sh (--restart )?[0-9]" >/dev/null || echo "collector not running: start it (bash master/grab.sh 15) so the lease is beaten" >&2
  exit 0
fi
# One collector at a time, including when Master restarts it.
if [ "${1:-}" = --desknext-demo ]; then   # desk/next skips AUTO_LANES unless AUTO_DESKNEXT=1
  eval "$(sed -n '/^next_free() {/,/^}/p' "$0")"; OUT=$(mktemp -d); NORMAL_LANES="n1 n2"; AUTO_LANES="auto1"; LANES="$NORMAL_LANES $AUTO_LANES"; : > "$OUT/busy-n1"; ok=1
  [ "$(next_free)" = n2 ] || ok=0; : > "$OUT/busy-n2"; [ -z "$(next_free)" ] || ok=0; [ "$(AUTO_DESKNEXT=1 next_free)" = auto1 ] || ok=0
  [ "$(AUTO_DESKNEXT_VALUE=1 next_free)" = auto1 ] || ok=0
  # value mode: &value=1 (+ valid kind / level) on auto slots only
  eval "$(sed -n '/^dn_query() {/,/return 0; }$/p;/^dn_fetch() {/,/^  curl -sS .*; }$/p' "$0")"
  [ -z "$(dn_query auto1)" ] && [ -z "$(AUTO_DESKNEXT_VALUE=1 dn_query n1)" ] || ok=0
  [ "$(AUTO_DESKNEXT_VALUE=1 dn_query auto1)" = "&value=1" ] || ok=0
  [ "$(AUTO_DESKNEXT_VALUE=1 DESKNEXT_KIND=value DESKNEXT_LEVEL=solid dn_query auto1)" = "&value=1&kind=value&level=solid" ] || ok=0
  [ "$(AUTO_DESKNEXT_VALUE=1 DESKNEXT_KIND='x&y' dn_query auto1)" = "&value=1" ] || ok=0
  # a take: 503 "restarted while answering" -> one more ask with handle, model and &value=1 only
  log() { echo "$*" >> "$OUT/log"; }; H=demo; DESK=http://desk.invalid
  curl() { local u; for u; do :; done; echo "$u" >> "$OUT/urls"; local o; o=$(printf '%s\n' "$@" | sed -n '/^-o$/{n;p}')
    if [ ! -e "$OUT/once" ]; then : > "$OUT/once"; echo '{"error":"restarted while answering"}' > "$o"; echo 503
    else echo '{"gap":{"id":"L-meta-1"}}' > "$o"; fi; }
  dn_fetch "&another=1&value=1&kind=value" "$OUT/a.json"
  [ "$(sed -n 2p "$OUT/urls")" = "http://desk.invalid/next?handle=demo&value=1&model=${PNP_MODEL:-claude-sonnet-5-5}" ] || ok=0
  grep -q L-meta-1 "$OUT/a.json" && grep -q TAKE-RETRY "$OUT/log" || ok=0
  rm -f "$OUT/once" "$OUT/urls"; dn_fetch "&another=1" "$OUT/b.json"   # no value asked: retry with handle and model only
  [ "$(sed -n 2p "$OUT/urls")" = "http://desk.invalid/next?handle=demo&model=${PNP_MODEL:-claude-sonnet-5-5}" ] || ok=0
  : > "$OUT/once"; rm -f "$OUT/urls"; dn_fetch "&another=1" "$OUT/c.json"   # a plain answer: one call, no retry
  [ "$(wc -l < "$OUT/urls")" = 1 ] || ok=0; unset -f curl
  rm -rf "$OUT"; [ $ok = 1 ] && { echo "desknext demo ok"; exit 0; }; echo "desknext demo FAILED"; exit 1
fi
lock_holders() { # pids with <lock file> open (the old collector and any child that inherited fd 9, e.g. its `sleep`)
  local f; f=$(readlink -f "$1")   # one find over /proc (the per-fd readlink loop took ~50 s)
  find /proc/[0-9]*/fd -maxdepth 1 -lname "$f" 2>/dev/null | cut -d/ -f3 | sort -u | grep -vx "$$"; }
if [ "${1:-}" = --restart-demo ]; then   # a leftover child holding the lock is found and killed, then the lock is free
  d=$(mktemp -d); ( exec 9>"$d/collector.lock"; flock 9; exec sleep 60 ) & sleep 0.3; ok=1
  [ -n "$(lock_holders "$d/collector.lock")" ] || ok=0; kill $(lock_holders "$d/collector.lock") 2>/dev/null; sleep 0.3
  exec 7>"$d/collector.lock"; flock -n 7 || ok=0; exec 7>&-; rm -rf "$d"
  [ $ok = 1 ] && { echo "restart demo ok"; exit 0; }; echo "restart demo FAILED"; exit 1
fi
if [ "${1:-}" = --restart ]; then   # Master's restart (Orchestrator 2026-11-29: a leftover `sleep 60` kept collector.lock 5 min):
  shift; h=$(lock_holders "$OUT/collector.lock")   # kill every holder of the lock, not just the main pid (never the process group:
  [ -n "$h" ] && { kill $h 2>/dev/null; sleep 2; h=$(lock_holders "$OUT/collector.lock"); [ -n "$h" ] && kill -9 $h 2>/dev/null; sleep 1; }   # it may be the caller's)
fi
exec 9>"$OUT/collector.lock"
flock -n 9 || { echo "collector already running (bash master/grab.sh --restart N kills every holder of collector.lock)" >&2; exit 0; }
exec 8>"$OUT/manager.lock"
N=${1:-30}; LANES="$NORMAL_LANES $AUTO_LANES"   # round robin over both; capacity (leases/capacity) caps the held units
next_normal=0; next_hard=0; hourly=$(( $(date +%s) + 3600 ))
dn_query() { # $1 = slot: extra desk/next query of an AUTO_LANES slot when AUTO_DESKNEXT_VALUE=1, else nothing.
  # Orchestrator 2026-12-01: join.txt documents &value=1; our desk/next trials never sent it, so the desk handed
  # auto slots families we do not cover. DESKNEXT_KIND / DESKNEXT_LEVEL add &kind= / &level= (invalid values dropped).
  [ "${AUTO_DESKNEXT_VALUE:-0}" = 1 ] || return 0
  case " $AUTO_LANES " in *" $1 "*) ;; *) return 0;; esac
  printf '&value=1'
  [[ "${DESKNEXT_KIND:-}" =~ ^(prove|refute|search|cut|value)$ ]] && printf '&kind=%s' "$DESKNEXT_KIND"
  [[ "${DESKNEXT_LEVEL:-}" =~ ^(warmup|solid|hard|open)$ ]] && printf '&level=%s' "$DESKNEXT_LEVEL"
  return 0; }
dn_fetch() { # $1 = query after handle=, $2 = answer file. join.txt ("A take"): after a 503 "restarted while answering" a
  # lease may have been issued; ask once more with only handle and model (+ &value=1 if it was asked), no &another=, &have=,
  # kind or level: a lease we already hold comes back (try_unlocked's CAPPED path), never a second one
  local code q=$1 m=${PNP_MODEL:-claude-sonnet-5-5}
  code=$(curl -sS --max-time 20 -o "$2" -w '%{http_code}' "$DESK/next?handle=$H$q&model=$m" 2>/dev/null) || return 1
  [ "$code" = 503 ] && grep -q "restarted while answering" "$2" 2>/dev/null || return 0
  case "$q" in *"&value=1"*) q="&value=1";; *) q=;; esac
  log "TAKE-RETRY desk/next 503 restarted while answering: asking again with handle${q:+ $q} only"
  curl -sS --max-time 20 -o "$2" "$DESK/next?handle=$H$q&model=$m" 2>/dev/null; }
try_unlocked() { # $1 = lane, $2 = extra query; returns 1 when the desk had nothing for us
  [ -e "$OUT/busy-$1" ] && return 1
  f="$OUT/.last.json"; retry_s=300
  dn_fetch "&another=1$(dn_query "$1")$2" "$f" || return 1
  # a step this handle already holds (note "already hold") belongs to the other session: never hand it on
  # gap null: the answer names when to ask again (retry_after_s, 1..3600 s); the caller waits that long
  read -r id retry_s <<< "$(python3 -c 'import json,re,sys; d=json.load(open(sys.argv[1])); g=d.get("gap"); ok=g and re.fullmatch(r"L-[a-z]+-\d+", g.get("id","")); w=d.get("retry_after_s"); print(g["id"] if ok else "-", w if type(w) is int and 1 <= w <= 3600 else 300)' "$f" 2>/dev/null)"
  if [ -z "$id" ] || [ "$id" = - ]; then   # NEXT-EMPTY at most once a minute: does the desk pace us, and how (Orchestrator 2026-11-28)
    [ $(( $(date +%s) - ${last_empty:-0} )) -ge 60 ] && { last_empty=$(date +%s)
      log "NEXT-EMPTY $1 retry_after=$retry_s note=$(python3 -I -c 'import json,sys; print(str(json.load(open(sys.argv[1])).get("note",""))[:80].replace("\n"," "))' "$f" 2>/dev/null)"; }
    return 1; fi
  # at its cap the desk hands back a step we already hold (note "release one to get another"): never give it to a 2nd lane
  # the desk re-issues that step under a NEW lease id (the old one then answers 410): keep the new one so beats keep working
  grep -qxF "$id" "$OUT"/busy-* 2>/dev/null && { mv "$f" "$OUT/$id.json"; log "CAPPED $1 $id already held, lease re-issued"; return 1; }
  if python3 -c 'import json,sys; sys.exit(0 if "already hold" in str(json.load(open(sys.argv[1])).get("note","")) else 1)' "$f"; then
    cp "$f" "$OUT/unassigned-$id.json"; log "RECONCILE $id held outside known lanes"; return 1
  fi
  mv "$f" "$OUT/$id.json"
  # verdicts (master/verdicts.txt, "<id> <reason> [blocker ids]"), read on every lease, no restart needed.
  # Lanes append their own releases there (fleet-tools/release.sh). A verdict with blockers (missing_lemma
  # waiting on other steps) stops applying once every blocker's file is on upstream main: the step goes to a lane.
  vline=$(awk -v i="$id" '$1==i{print; exit}' "$(dirname "$OUT")/verdicts.txt" 2>/dev/null)
  read -r _ why blockers <<< "$vline"; unblocked=
  # out_of_time / other say nothing about the statement: a re-offered unit goes to a lane again (Orchestrator 2026-11-27)
  case "$why" in out_of_time|other) why=; blockers= ;; esac
  if [ -n "$why" ] && [ -n "$blockers" ]; then
    open_b=""
    for b in $blockers; do
      gh api "repos/open-goat/pequalnp-proofs/contents/lean/PEqualNP/Outside/${b//-/_}.lean" --silent 2>/dev/null || open_b="$open_b $b"
    done
    [ -z "$open_b" ] && { log "UNBLOCKED $1 $id ($blockers merged)"; why=; unblocked=1; }
  fi
  # open families (always released missing_lemma by Master on 2026-11-25): match on the title
  [ -z "$why" ] && [ -z "$unblocked" ] && python3 -c 'import json,re,sys; t=json.load(open(sys.argv[1]))["gap"]["title"]; sys.exit(0 if re.search(r"seeded binary AND/OR.*erasure|erasure.*seeded binary AND/OR|[Pp]lane of order [34]|[Oo]rder[- ][34] plane|plane of order q|Fano plane: no circuit of at most 27|4-cycle-free|No-4-cycle|no cycle shorter than 5|G11|Petersen|Cubic piece, cycles|^Conjecture|^No AND/OR(/NOT)? circuit .* computes the edge function|^Resolution on the pigeonhole formula with 5 pigeons and 4 holes: (no refutation has at most 1[1-5][0-9]|some refutation has at most (1[1-4][0-9]|15[0-8])) lines|^Res\(⊕\) on the pigeonhole formula with 5 pigeons and 4 holes: (some|no) refutation has at most (1[0-4][0-9]|15[0-6]) lines", t) else 1)' "$OUT/$id.json" && why=missing_lemma
  # PM 3x3 lower-bound cases (Orchestrator 2026-11-27): true or not, no Lean route fits (LRAT at n=9 >> 512 KiB), and
  # they filled all 6 lanes. OFF by default since merged templates exist (L_meta_27743, L_meta_27763): SKIP_PM3=1 to skip.
  [ -z "$why" ] && [ "${SKIP_PM3:-0}" = 1 ] && python3 -c 'import json,sys; t=json.load(open(sys.argv[1]))["gap"]["title"]; sys.exit(0 if t.startswith("Perfect matching on a 3 by 3 graph: no normal-form circuit") else 1)' "$OUT/$id.json" && why=other
  # SKIP_FAMILIES on the plain path too (Master 2026-11-29: L-meta-59452 "Can one NOT gate shorten edge detection" is category other)
  if [ -z "$why" ] && fam "$OUT/$id.json"; then why=other; log "SKIPPED-FAMILY $1 $id other (title matches SKIP_FAMILIES)"; fi
  # FoldExtra/SyntacticFold defs absent from main (2026-11-26, 17774/17746): drop this line once they merge
  [ -z "$why" ] && python3 -c 'import json,sys; s=str(json.load(open(sys.argv[1]))["gap"].get("statement","")); sys.exit(0 if ("FoldExtra." in s or "SyntacticFold." in s) else 1)' "$OUT/$id.json" && why=does_not_elaborate
  # a negated step whose twin is merged upstream with exactly the negated statement is false (the owner's go, 2026-11-25)
  if [ -z "$why" ] && python3 -I "$(dirname "$(readlink -f "$0")")/twin_merged.py" "$OUT/$id.json"; then
    why=statement_seems_false
  fi
  # a step whose own PR is already open (someone else's) cannot be submitted by us: hand it back at once
  if [ -z "$why" ] && [ "$(gh pr list -R open-goat/pequalnp-proofs --state open --search "$id in:title" --json title --jq "[.[]|select(.title==\"$id\")]|length" 2>/dev/null)" -gt 0 ] 2>/dev/null; then
    why=other
  fi
  # The owner 2026-11-25 ~21:10: a negation whose positive twin (id - 1) already has someone else's open PR cannot give us a PR:
  # hand it back unjudged ("other") instead of spending a lane on it
  if [ -z "$why" ] && python3 -c 'import json,sys; t=json.load(open(sys.argv[1]))["gap"]["title"]; sys.exit(0 if t.startswith(("False:","It is false that")) else 1)' "$OUT/$id.json"; then
    twin="L-meta-$(( ${id#L-meta-} - 1 ))"
    [ "$(gh pr list -R open-goat/pequalnp-proofs --state open --search "$twin in:title" --json title --jq "[.[]|select(.title==\"$twin\")]|length" 2>/dev/null)" -gt 0 ] 2>/dev/null && why=other
  fi
  # The owner 2026-11-26 06:50: prioritise lower/reshape. upper (0/37 merged) and neg (0/169) go back unjudged ("other"), never to a lane.
  # ponytail: category.py title regexes; set SKIP_CATS= to lift the rule.
  if [ -z "$why" ] && [ -z "$unblocked" ]; then cat=$(python3 -I "$(dirname "$OUT")/../fleet-tools/category.py" "$OUT/$id.json" 2>/dev/null); case " ${SKIP_CATS-neg} " in *" ${cat#cut/} "*) why=other
    # negations of six_cert positives (twin merged 8252 times): statement_seems_false (Orchestrator 2026-11-28 18:15)
    grep -q '"title": "False: for the monotone six-input f' "$OUT/$id.json" && why=statement_seems_false
    log "SKIPPED $1 $id category=$cat $why";; esac; fi
  if [ -n "$why" ]; then
    lease=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$OUT/$id.json")
    curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=$why" >/dev/null 2>&1
    log "RELEASED $1 $id $why"
    [ "$id" = "$last_rel" ] && return 1   # the desk re-offers the same step: back off as usual
    last_rel=$id; return 2   # the desk did offer something: ask again on the next tick, no backoff
  fi
  echo "$id" > "$OUT/busy-$1"   # the busy file names the step, so beat() knows which lease to renew
  echo "$1" > "$OUT/last-assigned"
  log "LEASED $1 $id $OUT/$id.json"; auto "$1" "$id"
}
beat_unlocked() { # renew the lease of each busy lane; stop renewing it once the desk says it is over (410 etc.)
  for b in "$OUT"/busy-*; do
    [ -e "$b" ] || continue
    id=$(cat "$b"); [ -n "$id" ] && [ -e "$OUT/$id.json" ] || continue
    lease=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$OUT/$id.json" 2>/dev/null)
    code=$(curl -sS --max-time 20 -o "$OUT/.beat.json" -w '%{http_code}' -X POST "$DESK/beat?lease=$lease" 2>/dev/null)
    if [ "$code" = 410 ]; then
      : > "$b"
      if python3 -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])).get("withdrawn") is True else 1)' "$OUT/.beat.json" 2>/dev/null; then
        log "BEAT-WITHDRAWN ${b##*/busy-} $id (settled or stood down: do not submit)"
      else log "BEAT-END ${b##*/busy-} $id http=$code"; fi
    elif [ "$code" != 200 ]; then log "BEAT-ERROR ${b##*/busy-} $id http=$code"; fi
  done
}
orphans_unlocked() { # an auto slot whose autosolve died (killed at 04:50 on 2026-11-28: 5 slots beaten 2.5 h, nobody
  # working): busy file older than 10 min and no autosolve.sh for its unit -> a free NORMAL_LANES lane takes it, else released
  local s b id n lease
  for s in hold1 hold2 hold3 hold4; do b=$OUT/busy-$s; [ -s "$b" ] || continue; id=$(cat "$b")   # held units first
    for n in $(open_lanes "$OUT" "$NORMAL_LANES"); do [ -s "$OUT/busy-$n" ] && continue
      echo "$id" > "$OUT/busy-$n"; rm -f "$b"; log "AUTO-HANDOFF $s $n $id (held)"; log "LEASED $n $id $OUT/$id.json"; continue 2; done
    held_expired "$OUT" "$b" || continue   # lanes closed: Master has an hour to BAIL a held unit by hand, then it goes back to the desk
    lease=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$OUT/$id.json" 2>/dev/null)
    [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=out_of_time" >/dev/null 2>&1
    rm -f "$b"; log "AUTO-RELEASED $s $id out_of_time (held, lanes closed > ${HOLD_CLOSED_MIN:-60} min)"
  done
  for s in $AUTO_LANES; do b=$OUT/busy-$s; [ -s "$b" ] || continue; id=$(cat "$b")
    keep_unit "$id" && ! pgrep -f "autosolve.sh .*$id\.json" >/dev/null && hold_move "$OUT" "$s" "$id" && continue   # also held before this change
    [ -n "$(find "$b" -mmin +10)" ] && ! pgrep -f "autosolve.sh .*$id\.json" >/dev/null && ! pgrep -f "rcompile.sh .*refutes/$id\.lean" >/dev/null || continue   # lean_refute compiling: not an orphan
    keep_unit "$id" || log "AUTO-ORPHAN $s $id"   # a held L-lib / L-pcx unit (AUTO-HOLD) comes here at every beat, quietly
    for n in $(open_lanes "$OUT" "$NORMAL_LANES"); do [ -s "$OUT/busy-$n" ] && continue
      echo "$id" > "$OUT/busy-$n"; rm -f "$b"; log "AUTO-HANDOFF $s $n $id (orphan)"; log "LEASED $n $id $OUT/$id.json"; continue 2; done
    keep_unit "$id" && continue
    lease=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$OUT/$id.json" 2>/dev/null)
    [[ "$lease" =~ ^[0-9a-f-]{36}$ ]] && curl -sS --max-time 20 -X POST "$DESK/release?lease=$lease&reason=other" >/dev/null 2>&1
    rm -f "$b"; log "AUTO-RELEASED $s $id other (orphan)"
  done
}
box_up() { # the remote box answered within the last 2 min (one probe per minute at most; rrun.sh exit 76 = down)
  [ -s "$OUT/box" ] || return 1
  [ -n "$(find "$OUT/box.up" -mmin -1 2>/dev/null)" ] || { if RRUN_NOSYNC=1 "$OUT/../../fleet-tools/rrun.sh" -- true >/dev/null 2>&1; then touch "$OUT/box.up"; else rm -f "$OUT/box.up"; fi; }
  [ -n "$(find "$OUT/box.up" -mmin -2 2>/dev/null)" ]; }
next_free() { # round robin: first lane without a busy file, after the last one assigned; none at the desk's capacity
  local last l on= cap
  cap=$(cat "$OUT/capacity" 2>/dev/null)
  [ -n "$cap" ] && [ "$(cat "$OUT"/busy-* 2>/dev/null | grep -c .)" -ge "$cap" ] && return
  last=$(cat "$OUT/last-assigned" 2>/dev/null)
  case " $LANES " in *" $last "*) ;; *) on=1;; esac
  # all NORMAL_LANES busy: no lease for an auto slot either, its rc 2/3 would be released and lost for 1 h
  # (Owner/Orchestrator 2026-11-27: 6 solid units lost in a minute). ponytail: also pauses autosolve families then.
  local lane_free= n; for n in $NORMAL_LANES; do [ -e "$OUT/busy-$n" ] || lane_free=1; done
  for l in $LANES $LANES; do
    # AUTO_NEEDS_LANE=1 restores the 11-27 gate; default 0 (Orchestrator 2026-11-28 18:3x: lanes always busy, auto slots idle
    # since 18:01 while ~270 two-lit/RepSizeAtMost units/h went to other handles): an rc 2/3 with no lane free is released or parked
    [ "${AUTO_NEEDS_LANE:-0}" = 1 ] && [ -z "$lane_free" ] && case " $AUTO_LANES " in *" $l "*) [ "$l" = "$last" ] && on=1; continue;; esac
    # AUTO_DESKNEXT=0 (default, Orchestrator 2026-11-29: 49 blind desk/next leases on auto slots, 0 submitted): desk/next feeds lanes only;
    # auto slots get units by name from the board loop (grab.sh --unit <id> auto<k>). AUTO_DESKNEXT=1: old behaviour
    # AUTO_DESKNEXT_VALUE=1 opens the path too, asking with &value=1 (dn_query)
    [ "${AUTO_DESKNEXT:-0}" = 1 ] || [ "${AUTO_DESKNEXT_VALUE:-0}" = 1 ] || case " $AUTO_LANES " in *" $l "*) [ "$l" = "$last" ] && on=1; continue;; esac
    case $l in auto8|auto9|auto1[0-9]|auto2[0-9]) box_up || { [ "$l" = "$last" ] && on=1; continue; };; esac   # slots 8+ only while the box answers
    [ -n "$on" ] && [ ! -e "$OUT/busy-$l" ] && { echo "$l"; return; }
    [ "$l" = "$last" ] && on=1
  done
}
try() { flock 8; try_unlocked "$@"; local rc=$?; flock -u 8; return "$rc"; }
beat() { flock 8; orphans_unlocked; beat_unlocked; flock -u 8; }
next_beat=0
log "START interval=${N}s"
beat
next_beat=$(( $(date +%s) + 300 ))
while true; do
  now=$(date +%s)
  # box probe once a minute, in the background (Orchestrator 2026-11-29: with auto slots board-only nothing called box_up,
  # box.up went stale 06:03-10:12 and auto8..20 sat idle); rrun.sh writes box.down after 2 failed probes
  [ -n "$(find "$OUT/box.probe" -mmin -1 2>/dev/null)" ] || { touch "$OUT/box.probe"; box_up >/dev/null 2>&1 9>&- 8>&- & }
  r=$(curl -sS --max-time 15 -w '\n%{http_code}' "$DESK/stats" 2>/dev/null); code=${r##*$'\n'}; r=$(printf '%s' "${r%$'\n'*}" | python3 -c 'import json,sys; d=json.load(sys.stdin); print(d["offerable_now_ordinary"], d["offerable_now"]-d["offerable_now_ordinary"])' 2>/dev/null)
  set -- $r; n=${1:-0}; h=${2:-0}
  # normal lanes: one per session working on normal steps (normal = session Normal, normal2 = the next one)
  free=$(next_free)
  if [ -n "$free" ] && [ "$n" -gt 0 ] && [ "$now" -ge "$next_normal" ]; then
    try "$free" ""; [ $? -eq 1 ] && next_normal=$(( now + ${retry_s:-300} ))   # the desk's retry_after_s, else 300 s
  fi
  if [ -n "${HARD_STEPS:-}" ] && [ ! -e "$OUT/busy-hard" ] && { [ "$h" -ge 5 ] || [ "$now" -ge "$hourly" ]; } && [ "$now" -ge "$next_hard" ]; then
    hourly=$(( now + 3600 )); try hard "&hard=1" || next_hard=$(( now + ${retry_s:-300} ))
  fi
  if [ "$now" -ge "$next_beat" ]; then beat; next_beat=$(( now + 300 )); fi   # lease lasts 20 min, renew every 10
  # Fast poll during a wave (Orchestrator 2026-11-27): 5 s while ordinary units are offered and a lane is free, the
  # usual N otherwise; a 429 from the desk (rate limit) waits 60 s. ponytail: FAST_S=5, raise it if 429s show up.
  if [ "$code" = 429 ]; then log "RATE-LIMITED stats http=429"; sleep 60 9>&- 8>&-   # no child keeps the locks past a restart
  elif [ -n "$(next_free)" ] && [ "$n" -gt 0 ]; then sleep "${FAST_S:-5}" 9>&- 8>&-; else sleep "$N" 9>&- 8>&-; fi
done
