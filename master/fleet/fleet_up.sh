#!/bin/bash
# Master 2026-12-01 (in the repo since Harness2 2026-12-01): start the fleet's long-running loops as systemd --user services,
# so they survive a Claude Desktop quit (setsid/nohup children died with the app at 06:28 and 06:31).
# After a reboot or a Desktop restart: bash master/fleet/fleet_up.sh. Idempotent: a unit already active is left alone.
# State and logs stay in master/leases/ (gitignored); the code here. --list: the unit names, one per line.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
UNITS="pnp-collector pnp-board pnp-lanes-closed pnp-value6-cache pnp-value7-cache pnp-value7-wit pnp-table2-m14 pnp-submitted-link pnp-sixval-cache pnp-value6mig-cache"
[ "${1:-}" = --list ] && { printf '%s\n' $UNITS; exit 0; }
. "$D/fleet.env"
# KillMode: process for pnp-collector and pnp-board (autosolve runs they started must outlive a restart), mixed for the
# other loops (stop kills the whole group). A stopped process-mode unit whose group still holds processes stays loaded and
# systemd-run refuses to recreate it (Master 2026-12-01: a leftover `sleep 60`): leftover sleep / tail / grep children are
# killed; any other leftover (an autosolve in flight) is listed and the unit skipped: rerun once it ends.
leftovers() { local cg; cg=$(systemctl --user show -p ControlGroup --value "$1" 2>/dev/null)
  [ -n "$cg" ] && cat "/sys/fs/cgroup$cg/cgroup.procs" 2>/dev/null; }
run() { # <unit name> <cmd...>
  local u=$1 km=mixed p left; shift
  case $u in pnp-collector|pnp-board|pnp-demo-*) km=process;; esac
  systemctl --user is-active --quiet "$u" && { echo "$u already active"; return; }
  for p in $(leftovers "$u"); do case $(cat /proc/$p/comm 2>/dev/null) in sleep|tail|grep) kill "$p" 2>/dev/null;; esac; done
  sleep 0.5; left=$(leftovers "$u")
  if [ -n "$left" ]; then echo "$u NOT started: its old group still runs:"; ps -o pid=,args= -p "$(echo $left | tr ' ' ,)" | cut -c1-150; return 1; fi
  systemctl --user reset-failed "$u" 2>/dev/null
  systemd-run --user --unit="$u" --working-directory="$P" --collect -p KillMode=$km \
    --setenv=PATH="$HOME/.local/bin:/usr/local/bin:/usr/bin:/bin" --setenv=HOME="$HOME" "$@" && echo "$u started"
}
if [ "${1:-}" = --demo ]; then   # throwaway process-mode units: a sleep leftover is cleared, any other leftover blocks
  u=pnp-demo-$$ ok=1
  run "$u" bash -c 'while :; do sleep 60; done' >/dev/null || ok=0; sleep 1; systemctl --user stop "$u"
  run "$u" bash -c 'while :; do sleep 60; done' >/dev/null || ok=0          # sleep leftover: recreated
  sleep 1; systemctl --user stop "$u"; systemctl --user kill --kill-whom=all "$u" 2>/dev/null; sleep 1
  run "$u" bash -c 'python3 -c "import time; time.sleep(120)" & while :; do sleep 60; done' >/dev/null || ok=0
  sleep 1; systemctl --user stop "$u"; run "$u" true >/dev/null && ok=0     # python leftover: refused
  systemctl --user kill --kill-whom=all "$u" 2>/dev/null; systemctl --user stop "$u" 2>/dev/null; systemctl --user reset-failed "$u" 2>/dev/null
  [ $ok = 1 ] && { echo "fleet_up demo ok"; exit 0; }; echo "fleet_up demo FAILED"; exit 1
fi
run pnp-collector env SKIP_FAMILIES="$SKIP_FAMILIES" SKIP_CATS="$SKIP_CATS" NORMAL_LANES="$NORMAL_LANES" AUTO_LANES="$AUTO_LANES" \
  SLOTS_RANGE="$SLOTS_RANGE" PNP_MODEL="$PNP_MODEL" AUTO_DESKNEXT="$AUTO_DESKNEXT" EARLY_SUBMIT="${EARLY_SUBMIT:-}" FAST_S=60 bash master/grab.sh 60
run pnp-board bash "$D/board_supervise.sh"
run pnp-lanes-closed bash "$D/lanes_closed.sh"
run pnp-value6-cache bash "$D/value6_cache_loop.sh"
run pnp-value7-cache bash "$D/value7_cache_loop.sh"
run pnp-value7-wit bash "$D/value7_wit_loop.sh"
run pnp-table2-m14 bash "$D/table2_m14_loop.sh"
run pnp-submitted-link bash "$D/submitted_link.sh"
run pnp-sixval-cache bash "$D/sixval_cache_loop.sh"
run pnp-value6mig-cache bash "$D/value6mig_cache_loop.sh"
