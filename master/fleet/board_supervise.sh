#!/bin/bash
# restarts board_loop.sh if it dies; one instance. Log: master/leases/board/board.log
# Restart-safe under KillMode=process (Master 2026-12-01: `systemctl --user restart pnp-board` killed only this supervisor; the old
# loop had inherited the lock fd, kept it, and the new supervisor exited "already running"): the loop is started with the lock fd
# closed, and a new supervisor first stops any board_loop.sh of THIS folder still running (the old one's: only a supervisor starts
# loops). The autosolve runs the old loop started (grab.sh --unit ... &) are not touched: they outlive it as before.
if [ "${1:-}" = --demo ]; then   # Master's case on throwaway copies: a restart that kills only the supervisor (KillMode=process)
  t=$(mktemp -d); f=$t/r/master/fleet; mkdir -p "$f" "$t/st"; cp "$(readlink -f "$0")" "$f/board_supervise.sh"
  printf '#!/bin/bash\nsleep 300\n' > "$f/board_loop.sh"; ok=1; export SUPERVISE_STATE=$t/st
  loops() { pgrep -f "^bash $f/board_loop\.sh\$" | sort; }
  bash "$f/board_loop.sh" 9>"$t/st/other" & old=$!; sleep 0.5                  # a loop left from before
  bash "$f/board_supervise.sh" > "$t/out1" 2>&1 & s1=$!; sleep 4
  kill -0 $old 2>/dev/null && ok=0; [ "$(loops | wc -l)" = 1 ] || ok=0          # the old loop stopped, one new loop
  [ "$(bash "$f/board_supervise.sh")" = "already running" ] || ok=0            # one supervisor at a time
  l1=$(loops); kill $s1; sleep 0.5; [ "$(loops)" = "$l1" ] || ok=0              # KillMode=process: the loop survives its supervisor
  bash "$f/board_supervise.sh" > "$t/out2" 2>&1 & s2=$!; sleep 4
  grep -q "already running" "$t/out2" && ok=0; kill -0 $s2 2>/dev/null || ok=0  # the new supervisor runs (the bug: it exited)
  kill -0 $l1 2>/dev/null && ok=0; [ "$(loops | wc -l)" = 1 ] || ok=0          # it replaced the stale loop: still one
  kill $s2 2>/dev/null; kill $(loops) 2>/dev/null; sleep 0.3; rm -rf "$t"
  [ $ok = 1 ] && { echo "board_supervise demo ok"; exit 0; }; echo "board_supervise demo FAILED"; exit 1
fi
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"; S=${SUPERVISE_STATE:-$P/master/leases/board}
exec 9>"$S/supervise.v2.lock"; flock -n 9 || { echo "already running"; exit 0; }
stale() { pgrep -f "^bash $(printf '%s' "$D" | sed 's/[.[\*^$]/\\&/g')/board_loop\.sh\$"; }
p=$(stale); [ -n "$p" ] && { echo "$(date -u +%T) supervisor start: stopping a board_loop.sh left by the previous supervisor: $p" >> "$S/board.log"
  kill $p 2>/dev/null; sleep 2; p=$(stale); [ -n "$p" ] && kill -9 $p 2>/dev/null; }
while true; do
  MAX=3 bash "$D/board_loop.sh" >> "$S/board.log" 2>&1 9>&-
  echo "$(date -u +%T) board_loop exited rc=$?, restarting in 10 s" >> "$S/board.log"; sleep 10 9>&-
done
