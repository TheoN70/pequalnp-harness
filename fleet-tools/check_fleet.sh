#!/usr/bin/env bash
# Fleet health and mode, read-only (owner 2026-11-29, /check-fleet). One line per check: OK / WARN / KO <check> <detail>,
# then MODE lines. Exit 0 all OK, 1 any WARN, 2 any KO.
#   check_fleet.sh            live check
#   check_fleet.sh --demo     self-check on a fake leases dir (no network, fake process names)
set -u
T=$(dirname "$(readlink -f "$0")"); L=${CHECK_LEASES:-$(dirname "$T")/master/leases}
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); mkdir -p "$d/board"; echo 12 > "$d/capacity"; echo 42 > "$d/busy-auto1"; : > "$d/busy-normal"
  touch "$d/lanes.closed" "$d/offerable.prev" "$d/board.json"; echo "$(date -u +%T) LEASED auto1 L-meta-42 x" > "$d/events.log"
  out=$(CHECK_LEASES="$d" COLLECTOR_PAT='[n]o-such-collector' BOARD_PAT='[n]o-such-board' STATS_FILE=/dev/null CHECK_UNIT_STATE=inactive "$0"); rc=$?
  ok=1; echo "$out" | grep -q '^KO collector' || ok=0; echo "$out" | grep -q '^OK cron-stall_alert' || ok=0
  echo "$out" | grep -q '^KO unit-pnp-collector inactive' || ok=0; echo "$out" | grep -q '^WARN unit-pnp-value7-wit inactive' || ok=0
  echo "$out" | grep -q '^MODE lanes closed' || ok=0; echo "$out" | grep -q '^MODE held 1/12' || ok=0; [ $rc = 2 ] || ok=0
  echo "$(( $(date +%s) - 600 )) Resource out of stock 'POP2-32C-128G'" > "$d/box.nostock"; echo "srv zone" > "$d/box.scw"
  out=$(CHECK_LEASES="$d" COLLECTOR_PAT='[n]o-such-collector' BOARD_PAT='[n]o-such-board' STATS_FILE=/dev/null CHECK_UNIT_STATE=inactive "$0")
  echo "$out" | grep -qE '^WARN box-stock the last start failed 1[0-9] min ago: Resource out of stock' || ok=0           # box.nostock shown with its age
  rm -rf "$d"; [ $ok = 1 ] && { echo "check_fleet demo ok"; exit 0; }; echo "check_fleet demo FAILED"; echo "$out"; exit 1
fi
worst=0
say() { echo "$1 $2 $3"; case $1 in WARN) [ $worst -lt 1 ] && worst=1;; KO) worst=2;; esac; }
age() { [ -e "$1" ] && echo $(( ($(date +%s) - $(stat -c %Y "$1")) / 60 )) || echo 99999; }   # minutes since mtime
# processes
cp=$(pgrep -f "${COLLECTOR_PAT:-[b]ash master/grab.sh (--restart )?[0-9]+$}" | head -1)
[ -n "$cp" ] && say OK collector "pid $cp" || say KO collector "grab.sh is not running"
pgrep -f "${BOARD_PAT:-[b]oard_loop.sh$}" >/dev/null && say OK board-loop running || say KO board-loop "board_loop.sh is not running"
[ -e "$L/lanes.closed" ] && { pgrep -f "${CLOSED_PAT:-[l]anes_closed.sh$}" >/dev/null && say OK lanes-closed-keeper running || say WARN lanes-closed-keeper "lanes.closed set but lanes_closed.sh not running"; }
# systemd --user services of master/fleet/fleet_up.sh (Orchestrator 2026-12-01): collector and board KO when down, the others WARN
for u in $(bash "$(dirname "$T")/master/fleet/fleet_up.sh" --list 2>/dev/null); do
  st=${CHECK_UNIT_STATE:-$(systemctl --user show -p ActiveState --value "$u" 2>/dev/null)}; st=${st:-unknown}
  if [ "$st" = active ]; then say OK "unit-$u" active
  else case $u in pnp-collector|pnp-board) lv=KO;; *) lv=WARN;; esac; say $lv "unit-$u" "$st (restart: bash master/fleet/fleet_up.sh)"; fi
done
a=$(age "$L/board.json"); [ "$a" -le 3 ] && say OK board-read "board.json ${a} min old" || say KO board-read "board.json ${a} min old (> 3)"
a=$(age "$L/events.log"); [ "$a" -le 15 ] && say OK events "last line ${a} min ago" || say WARN events "no collector event for ${a} min"
# cron jobs leave fresh files behind
a=$(age "$L/offerable.prev"); [ "$a" -le 25 ] && say OK cron-stall_alert "ran ${a} min ago" || say KO cron-stall_alert "offerable.prev ${a} min old: cron line missing?"
# machine
fr=$(df -BG --output=avail "$L" | tail -1 | tr -dc 0-9); [ "$fr" -ge 20 ] && say OK disk "${fr} GB free" || { [ "$fr" -ge 10 ] && say WARN disk "${fr} GB free" || say KO disk "${fr} GB free"; }
mem=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); [ "$mem" -ge 8 ] && say OK memory "${mem} GB available" || { [ "$mem" -ge 4 ] && say WARN memory "${mem} GB available" || say KO memory "${mem} GB available"; }
# remote box
if [ -s "$L/box.scw" ]; then
  st=$(cat "$L/box-auto.state" 2>/dev/null || echo unknown); a=$(age "$L/box.up")
  if [ "$st" = running ]; then [ "$a" -le 3 ] && say OK box "running, answers (probe ${a} min ago)" || say WARN box "running per scw but last probe ${a} min ago"
  else say OK box "state ${st} (box_auto starts it on demand)"; fi
  # Scaleway "Resource out of stock" (Harness2 2026-12-02): box_auto writes "<epoch> <message>" to box.nostock on every failed start, removes it on success
  if [ -s "$L/box.nostock" ]; then ns=$(cut -d' ' -f1 "$L/box.nostock"); na=$(( ($(date +%s) - ns) / 60 ))
    say WARN box-stock "the last start failed ${na} min ago: $(cut -d' ' -f2- "$L/box.nostock" | cut -c1-100) (box-only routes exit 2; retried while a box.need is fresh)"; fi
else say WARN box "box_auto off (no box.scw)"; fi
# desk
off=$( { [ -n "${STATS_FILE:-}" ] && cat "$STATS_FILE" || curl -sf --retry 2 --max-time 20 https://pequalnp.com/desk/stats; } 2>/dev/null \
  | python3 -I -c 'import json,sys; print(int(json.load(sys.stdin).get("offerable_now", 0)))' 2>/dev/null)
[ -n "$off" ] && say OK desk "${off} units offerable" || say WARN desk "desk/stats did not answer"
# recent alerts (2 h)
n=$(awk -v t="$(date -u -d '-2 hours' +%FT%T)" '$1 >= t' "$L/alerts.log" 2>/dev/null | wc -l)
[ "$n" = 0 ] && say OK alerts "none in 2 h" || say WARN alerts "$n in 2 h, last: $(tail -1 "$L/alerts.log" | cut -c1-100)"
# mode
held=$(grep -l . "$L"/busy-* 2>/dev/null | wc -l); cap=$(cat "$L/capacity" 2>/dev/null || echo "?")
[ -e "$L/lanes.closed" ] && echo "MODE lanes closed (off-wave)" || echo "MODE lanes open"
echo "MODE held ${held}/${cap}: $(for f in $(grep -l . "$L"/busy-* 2>/dev/null); do echo -n "${f##*busy-}=$(cat "$f") "; done)"
if [ -n "$cp" ]; then e=$(tr '\0' '\n' < /proc/"$cp"/environ 2>/dev/null)
  echo "MODE auto slots: $( echo "$e" | grep -q '^AUTO_DESKNEXT=1' && echo 'desk/next + board' || echo 'board only')"
  echo "MODE skip families: $(echo "$e" | sed -n 's/^SKIP_FAMILIES=//p' | cut -c1-160)"; fi
b=$(grep -E '^BURST' "$L/board/board.log" 2>/dev/null | tail -1)
[ -n "$b" ] && echo "MODE last burst: $(echo "$b" | cut -c1-120)"
[ -n "$off" ] && [ "$off" -ge 1500 ] && echo "MODE wave likely: desk offers $off"
exit $worst
