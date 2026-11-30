#!/bin/bash
# Measure one wave on the local machine (Orchestrator 2026-11-30, after the heavy_lock.sh install):
#   wave_sample.sh [--wait-burst] [minutes (60)] [interval s (15)]
# --wait-burst: first wait for a new BURST line in master/leases/board/board.log (the board loop writes one when >= 5
# covered units are offerable), then sample. Every interval: local Lean checks running (tools/pnp.sh check), units held,
# pnpfleet.slice memory, MemAvailable, oom_kill, load. Report on stdout and in master/leases/wave-<UTC start>.txt:
# checks at once (max, and samples per count), slice peak, MemAvailable min, oom_kill delta, AUTO-SUBMITTED / AUTO-FAIL /
# AUTO-RELEASED in events.log during the window (units/h), and the heavy_lock wait lines of the units started in it.
# Read-only: leases nothing, touches no lock. `--demo`: 3 samples at 1 s, no wait.
set -u
T=$(dirname "$(readlink -f "$0")"); L=$(dirname "$T")/master/leases
wait=; [ "${1:-}" = --wait-burst ] && { wait=1; shift; }
if [ "${1:-}" = --demo ]; then mins=0; iv=1; n=3; else mins=${1:-60}; iv=${2:-15}; n=$(( mins * 60 / iv )); fi
if [ -n "$wait" ]; then
  b0=$(grep -c "^BURST" "$L/board/board.log" 2>/dev/null || echo 0)
  until [ "$(grep -c "^BURST" "$L/board/board.log" 2>/dev/null || echo 0)" -gt "$b0" ]; do sleep 20; done
fi
B=/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/pnpfleet.slice
oom() { awk '/^oom_kill /{print $2}' "$B/memory.events" 2>/dev/null || echo 0; }
start=$(date -u +%FT%TZ); e0=$(wc -l < "$L/events.log"); o0=$(oom); S=$(mktemp)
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
  [ -n "$waits" ] && { echo "check lock lines of the units started in the window:"; echo "$waits"; }
} | tee "$R"
rm -f "$S"
