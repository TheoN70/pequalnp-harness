#!/bin/bash
# restarts board_loop.sh if it dies; one instance (flock on the state dir's lock, shared with the old copy). Log: master/leases/board/board.log
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"; S=$P/master/leases/board
exec 9>"$S/supervise.lock"; flock -n 9 || { echo "already running"; exit 0; }
while true; do
  MAX=3 bash "$D/board_loop.sh" >> "$S/board.log" 2>&1
  echo "$(date -u +%T) board_loop exited rc=$?, restarting in 10 s" >> "$S/board.log"; sleep 10
done
