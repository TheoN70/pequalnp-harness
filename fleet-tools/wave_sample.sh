#!/bin/bash
# Measure one wave on the local machine (Orchestrator 2026-11-30, after the heavy_lock.sh install):
#   wave_sample.sh [--wait-burst] [minutes (60)] [interval s (15)]
# --wait-burst: first wait until the board loop really has candidates (a new FAMILY-WARM new-id line, or a new BURST
# line while board.cand is non-empty: see fired() below), then sample. Every interval: local Lean checks running (tools/pnp.sh check), units held,
# pnpfleet.slice memory, MemAvailable, oom_kill, load. Report on stdout and in master/leases/wave-<UTC start>.txt:
# checks at once (max, and samples per count), slice peak, MemAvailable min, oom_kill delta, AUTO-SUBMITTED / AUTO-FAIL /
# AUTO-RELEASED in events.log during the window (units/h), and the heavy_lock wait lines of the units started in it.
# Read-only: leases nothing, touches no lock. `--demo`: 3 samples at 1 s, no wait.
set -u
T=$(dirname "$(readlink -f "$0")"); L=$(dirname "$T")/master/leases
wait=; [ "${1:-}" = --wait-burst ] && { wait=1; shift; }
if [ "${1:-}" = --demo ]; then mins=0; iv=1; n=3; else mins=${1:-60}; iv=${2:-15}; n=$(( mins * 60 / iv )); fi
# Trigger (Orchestrator 2026-11-30 17:4x: 16:42-17:42 sampled an idle hour, BURST lines print every minute while every
# family is cold): a new "FAMILY-WARM ... new-id" line, or a new BURST line while board.cand is non-empty (rr_sort.py
# empties it when every family is cold). Never while deskhold.until holds a future epoch (desk "Handing out new steps is
# paused": 18:55-19:55 sampled an hour of 0 leases on BURST lines), nor within DESKHOLD_GRACE_S (120) s after it ends: the board loop
# renews a still-paused hold ~5 s after expiry (19:57:59 fired in that gap). fired <board dir> <line offset>: exit 0 when the wave started.
fired() { local new dh; new=$(tail -n +"$(( $2 + 1 ))" "$1/board.log" 2>/dev/null)
  dh=$(cat "$1/deskhold.until" 2>/dev/null); [ -n "$dh" ] && [ "$(( dh + ${DESKHOLD_GRACE_S:-120} ))" -gt "$(date +%s)" ] 2>/dev/null && return 1
  echo "$new" | grep -q "^FAMILY-WARM .* new-id" && return 0
  echo "$new" | grep -q "^BURST" && [ -s "$1/board.cand" ] && return 0; return 1; }
if [ "${1:-}" = --demo ]; then   # trigger check on a fake board dir, then the 3-sample run below
  d=$(mktemp -d); ok=1; printf 'BURST 10:00:00 330 offerable\n' > "$d/board.log"; : > "$d/board.cand"
  echo "BURST 10:01:00 330 offerable" >> "$d/board.log"; fired "$d" 1 && ok=0                          # burst, cand empty: wait
  echo "L-meta-1 40 value7" > "$d/board.cand"; echo $(( $(date +%s) + 300 )) > "$d/deskhold.until"
  fired "$d" 1 && ok=0; echo $(( $(date +%s) - 30 )) > "$d/deskhold.until"                              # desk hold: wait
  fired "$d" 1 && ok=0; rm "$d/deskhold.until"                                                         # hold just ended: wait
  fired "$d" 1 || ok=0                                                                                 # burst, cand non-empty: go
  : > "$d/board.cand"; echo "FAMILY-WARM 10:02:00 value7 timeout" >> "$d/board.log"; fired "$d" 2 && ok=0  # timeout warm: wait
  echo "FAMILY-WARM 10:03:00 value7 new-id (115600 > 115503)" >> "$d/board.log"; fired "$d" 2 || ok=0  # new-id warm: go
  rm -rf "$d"; [ $ok = 1 ] && echo "trigger demo ok" || { echo "trigger demo FAILED"; exit 1; }
fi
if [ -n "$wait" ]; then
  w0=$(wc -l < "$L/board/board.log" 2>/dev/null || echo 0)
  until fired "$L/board" "$w0"; do sleep 20; done
fi
B=/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/pnpfleet.slice
oom() { awk '/^oom_kill /{print $2}' "$B/memory.events" 2>/dev/null || echo 0; }
start=$(date -u +%FT%TZ); e0=$(wc -l < "$L/events.log"); b0=$(wc -l < "$L/board/board.log" 2>/dev/null || echo 0); o0=$(oom); S=$(mktemp)
for i in $(seq 1 "$n"); do
  echo "$(date -u +%T) $(pgrep -fc 'tools/pnp[.]sh check') $(( $(cat "$B/memory.current" 2>/dev/null || echo 0) / 1048576 )) $(awk '/^MemAvailable:/{print int($2/1024)}' /proc/meminfo) $(cut -d' ' -f1 /proc/loadavg) $(grep -l . "$L"/busy-* 2>/dev/null | wc -l)" >> "$S"
  [ "$i" -lt "$n" ] && sleep "$iv"
done
end=$(date -u +%FT%TZ); o1=$(oom); ev=$(tail -n +"$((e0 + 1))" "$L/events.log")
cnt() { echo "$ev" | grep -c " $1 " ; }
sub=$(cnt AUTO-SUBMITTED); fail=$(cnt AUTO-FAIL); rel=$(cnt AUTO-RELEASED); leased=$(cnt LEASED)
ids=$(echo "$ev" | awk '$2=="AUTO-START"{print $4}' | sort -u)
waits=$(for i in $ids; do grep -h "^heavy:" "$L/auto-$i.log" 2>/dev/null; done | sort | uniq -c | sort -rn | head -8)
secs=$(( $(date -d "$end" +%s) - $(date -d "$start" +%s) )); [ "$secs" -gt 0 ] || secs=1
R="$L/wave-${start//:/}.txt"; [ "$mins" = 0 ] && R=/dev/null
{ echo "wave sample $start -> $end ($n samples, every ${iv}s)"
  awk '{c[$2]++; if ($3 > s) s = $3; if (m == "" || $4 < m) m = $4; if ($5 > l) l = $5; if ($6 > h) h = $6}
       END {mx = 0; for (k in c) if (k + 0 > mx) mx = k + 0
            printf "checks at once: max %d (", mx; for (k = 0; k <= mx; k++) printf "%s%d: %d", (k ? ", " : ""), k, c[k] + 0; printf " samples)\n";
            printf "pnpfleet.slice peak %d MB, MemAvailable min %d MB, load max %s, units held max %d\n", s, m, l, h}' "$S"
  echo "oom_kill delta: $(( o1 - o0 )) (from $o0 to $o1)"
  echo "events: LEASED $leased, AUTO-SUBMITTED $sub, AUTO-FAIL $fail, AUTO-RELEASED $rel; units/h submitted: $(( sub * 3600 / secs ))"
  # Orchestrator 2026-11-30: the desk's check-queue cap binds; board_loop pauses 5 min on each refusal (PAUSE-QUEUE in board.log)
  tail -n +"$((b0 + 1))" "$L/board/board.log" 2>/dev/null | awk -v w="$secs" '$1 ~ /^PAUSE-/ {n[$1]++}
    $1 == "PAUSE-QUEUE" {split($2, t, ":"); s = t[1] * 3600 + t[2] * 60 + t[3]; if (p != "" && s < p) s += 86400
      e = s + 300; if (s < ce) {if (e > ce) {m += e - ce; ce = e}} else {m += 300; ce = e}; p = s}
    END {if (m > w) m = w; printf "board pauses: PAUSE-QUEUE %d min paused (%d refusals)", m / 60, n["PAUSE-QUEUE"]
      for (k in n) if (k != "PAUSE-QUEUE") printf ", %s %d", k, n[k]; printf "\n"}'
  [ -n "$waits" ] && { echo "check lock lines of the units started in the window:"; echo "$waits"; }
} | tee "$R"
rm -f "$S"
