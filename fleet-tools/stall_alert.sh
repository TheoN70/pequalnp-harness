#!/usr/bin/env bash
# Fleet stall alert (owner's plan 2026-11-29), cron every 10 min:  */10 * * * * <harness>/fleet-tools/stall_alert.sh
# Causes: collector dead, disk under DISK_MIN_G (10) GB free, box running but box.up > 10 min old, busy-* units held but no SUBMITTED line in events.log
# for 60 min. Each: notify-send + a line in master/leases/alerts.log, at most once per cause per hour.
#   stall_alert.sh --demo   self-check in a temp dir (fake notify-send, fake collector pattern)
set -u
T=$(dirname "$(readlink -f "$0")"); L=${ALERT_LEASES:-$(dirname "$T")/master/leases}
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); mkdir -p "$d/bin"; printf '#!/bin/sh\necho "$*" >> %s/notes\n' "$d" > "$d/bin/notify-send"; chmod +x "$d/bin/notify-send"
  run() { PATH="$d/bin:$PATH" ALERT_LEASES="$d" COLLECTOR_PAT="[n]o-such-collector" DISK_MIN_G=${1:-0} "$0"; }
  ok=1; echo 42 > "$d/busy-auto1"; echo "$(date -u -d '-2 hours' +%T) AUTO-SUBMITTED auto1 x" > "$d/events.log"
  run; grep -q collector "$d/alerts.log" && grep -q stall "$d/alerts.log" || ok=0       # dead + stalled
  run; [ "$(wc -l < "$d/alerts.log")" = 2 ] || ok=0                                       # same causes: not again within the hour
  run 999999; grep -q disk "$d/alerts.log" || ok=0                                        # low disk
  echo 5 > "$d/box.free"; run 10; grep -q box-disk "$d/alerts.log" || ok=0                          # box disk low
  echo running > "$d/box-auto.state"; touch -d '-20 min' "$d/box.up"; run 10; grep -q box-stale "$d/alerts.log" || ok=0   # box up per scw, probe stale
  [ "$(wc -l < "$d/notes")" = 5 ] || ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "stall_alert demo ok"; exit 0; }; echo "stall_alert demo FAILED"; exit 1
fi
now=$(date +%s)
alert() {   # cause, text
  local s="$L/alerts.$1"; [ -n "$(find "$s" -mmin -60 2>/dev/null)" ] && return; touch "$s"
  echo "$(date -u +%FT%TZ) $1 $2" >> "$L/alerts.log"; notify-send -u critical "pequalnp fleet: $1" "$2" 2>/dev/null; }
pgrep -f "${COLLECTOR_PAT:-[b]ash master/grab.sh}" >/dev/null || alert collector "grab.sh is not running"
fr=$(df -BG --output=avail "$L" | tail -1 | tr -dc 0-9); [ "$fr" -ge "${DISK_MIN_G:-10}" ] || alert disk "only ${fr} GB free"
bf=$(find "$L/box.free" -mmin -70 2>/dev/null | head -1)   # box disk, as rrun.sh last saw it (fresh only)
[ -n "$bf" ] && [ "$(cat "$bf")" -lt "${DISK_MIN_G:-10}" ] 2>/dev/null && alert box-disk "remote box has only $(cat "$bf") GB free"
st=$(find "$L/box-auto.state" -mmin -5 2>/dev/null | head -1)   # box_auto saw the instance running (scw) in the last 5 min
[ -n "$st" ] && [ "$(cat "$st")" = running ] && [ -z "$(find "$L/box.up" -mmin -10 2>/dev/null)" ] && alert box-stale "box running (scw) but box.up older than 10 min: auto8+ idle"
if cat "$L"/busy-* 2>/dev/null | grep -q .; then   # units held: something should be submitted within the hour
  last=$(grep SUBMITTED "$L/events.log" 2>/dev/null | tail -1 | cut -d' ' -f1)
  ago=99999; if [ -n "$last" ]; then ago=$(( now - $(date -u -d "$last" +%s) )); [ $ago -lt 0 ] && ago=$((ago + 86400)); fi   # HH:MM:SS UTC: last seen yesterday
  [ $ago -ge 3600 ] && alert stall "units held, no submit for $((ago / 60)) min (last: ${last:-none})"
fi
exit 0
