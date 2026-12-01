#!/bin/bash
# Master 2026-12-01 (in the repo since Harness2 2026-12-01): start the fleet's long-running loops as systemd --user services,
# so they survive a Claude Desktop quit (setsid/nohup children died with the app at 06:28 and 06:31).
# After a reboot or a Desktop restart: bash master/fleet/fleet_up.sh. Idempotent: a unit already active is left alone.
# State and logs stay in master/leases/ (gitignored); the code here. --list: the unit names, one per line.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
UNITS="pnp-collector pnp-board pnp-lanes-closed pnp-value6-cache pnp-value7-cache pnp-value7-wit pnp-table2-m14 pnp-submitted-link"
[ "${1:-}" = --list ] && { printf '%s\n' $UNITS; exit 0; }
. "$D/fleet.env"
run() { # <unit name> <cmd...>
  local u=$1; shift
  systemctl --user is-active --quiet "$u" && { echo "$u already active"; return; }
  systemctl --user reset-failed "$u" 2>/dev/null
  systemd-run --user --unit="$u" --working-directory="$P" --collect -p KillMode=process \
    --setenv=PATH="$HOME/.local/bin:/usr/local/bin:/usr/bin:/bin" --setenv=HOME="$HOME" "$@" && echo "$u started"
}
run pnp-collector env SKIP_FAMILIES="$SKIP_FAMILIES" SKIP_CATS="$SKIP_CATS" NORMAL_LANES="$NORMAL_LANES" AUTO_LANES="$AUTO_LANES" \
  SLOTS_RANGE="$SLOTS_RANGE" PNP_MODEL="$PNP_MODEL" AUTO_DESKNEXT="$AUTO_DESKNEXT" FAST_S=60 bash master/grab.sh 60
run pnp-board bash "$D/board_supervise.sh"
run pnp-lanes-closed bash "$D/lanes_closed.sh"
run pnp-value6-cache bash "$D/value6_cache_loop.sh"
run pnp-value7-cache bash "$D/value7_cache_loop.sh"
run pnp-value7-wit bash "$D/value7_wit_loop.sh"
run pnp-table2-m14 bash "$D/table2_m14_loop.sh"
run pnp-submitted-link bash "$D/submitted_link.sh"
