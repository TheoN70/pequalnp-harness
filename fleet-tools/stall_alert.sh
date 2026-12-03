#!/usr/bin/env bash
# Fleet stall alert (owner's plan 2026-11-29), cron every 10 min:  */10 * * * * <harness>/fleet-tools/stall_alert.sh
# Causes: collector dead, disk under DISK_MIN_G (10) GB free, box running but box.up > 10 min old, busy-* units held but no SUBMITTED line in events.log
# for 60 min. Each: notify-send + a line in master/leases/alerts.log, at most once per cause per hour.
#   stall_alert.sh --demo   self-check in a temp dir (fake notify-send, fake collector pattern)
set -u
T=$(dirname "$(readlink -f "$0")"); L=${ALERT_LEASES:-$(dirname "$T")/master/leases}
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); mkdir -p "$d/bin"; printf '#!/bin/sh\necho "$*" >> %s/notes\n' "$d" > "$d/bin/notify-send"; chmod +x "$d/bin/notify-send"
  : > "$d/none"; run() { STATS_FILE="${STATS_FILE:-$d/none}" PATH="$d/bin:$PATH" ALERT_LEASES="$d" COLLECTOR_PAT="[n]o-such-collector" DISK_MIN_G=${1:-0} "$0"; }
  ok=1; echo 42 > "$d/busy-auto1"; echo "$(date -u -d '-2 hours' +%T) AUTO-SUBMITTED auto1 x" > "$d/events.log"
  run; grep -q collector "$d/alerts.log" && grep -q stall "$d/alerts.log" || ok=0       # dead + stalled
  run; [ "$(wc -l < "$d/alerts.log")" = 2 ] || ok=0                                       # same causes: not again within the hour
  run 999999; grep -q disk "$d/alerts.log" || ok=0                                        # low disk
  echo 5 > "$d/box.free"; run 10; grep -q box-disk "$d/alerts.log" || ok=0                          # box disk low
  echo running > "$d/box-auto.state"; touch -d '-20 min' "$d/box.up"; run 10; grep -q box-stale "$d/alerts.log" || ok=0   # box up per scw, probe stale
  mkdir -p "$d/board"; : > "$d/board/board.all"; touch -d '-30 min' "$d/board/board.hist"
  python3 -c 'import json; json.dump({"gaps": [{"id": "L-meta-%d" % i, "offerable": True, "title": "Can one NOT gate shorten edge detection on 7?" if i < 400 else "New thing %d" % i} for i in range(541)]}, open("'"$d"'/board.json", "w"))'
  echo '{"offerable_now": 541}' > "$d/st.json"; SKIP_FAMILIES='Can one NOT gate shorten edge detection' STATS_FILE="$d/st.json" run 10
  grep -q board-blind "$d/alerts.log" && ok=0; rm "$d/board.json"; rm -f "$d/offerable.prev"   # 141 outside SKIP_FAMILIES: no alarm (Orchestrator 2026-12-01)
  echo '{"offerable_now": 700}' > "$d/st.json"; STATS_FILE="$d/st.json" run 10; grep -q board-blind "$d/alerts.log" || ok=0   # blind board, no wave yet
  grep -q ' wave ' "$d/alerts.log" && ok=0; touch -d '-15 min' "$d/offerable.prev"
  echo '{"offerable_now": 1200}' > "$d/st.json"; STATS_FILE="$d/st.json" run 10; grep -q ' wave ' "$d/alerts.log" || ok=0  # 700 -> 1200 (x1.7)
  [ "$(wc -l < "$d/notes")" = 7 ] || ok=0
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
  last=$(grep -E "^[0-9:]{8} .*SUBMITTED" "$L/events.log" 2>/dev/null | tail -1 | cut -d' ' -f1)
  ago=99999; if [ -n "$last" ]; then ago=$(( now - $(date -u -d "$last" +%s) )); [ $ago -lt 0 ] && ago=$((ago + 86400)); fi   # HH:MM:SS UTC: last seen yesterday
  [ $ago -ge 3600 ] && alert stall "units held, no submit for $((ago / 60)) min (last: ${last:-none})"
fi
# Wave detection on desk/stats, family-blind (owner 2026-11-29: a 3,000-unit one-a-side wave under new titles went unseen for hours).
# wave: offerable_now >= WAVE_MIN (1500) or >= 1.5x the value 10+ min ago; board-blind: desk offers > 500 but board.all empty for 15+ min.
off=$( { [ -n "${STATS_FILE:-}" ] && cat "$STATS_FILE" || curl -sf --retry 2 --retry-delay 5 --max-time 30 https://pequalnp.com/desk/stats; } 2>/dev/null \
  | python3 -I -c 'import json,sys; print(int(json.load(sys.stdin).get("offerable_now", 0)))' 2>/dev/null)
if [ -n "$off" ]; then
  prev=$(cat "$L/offerable.prev" 2>/dev/null || echo "")
  if [ -n "$prev" ] && [ -n "$(find "$L/offerable.prev" -mmin +9 2>/dev/null)" ]; then
    [ "$off" -ge "${WAVE_MIN:-1500}" ] || [ $((off * 2)) -ge $((prev * 3)) -a "$off" -ge 300 ] && alert wave "desk offers $off units (was $prev): check board titles, new family?"
    echo "$off" > "$L/offerable.prev"
  elif [ -z "$prev" ]; then echo "$off" > "$L/offerable.prev"; [ "$off" -ge "${WAVE_MIN:-1500}" ] && alert wave "desk offers $off units"; fi
  ba="$L/board/board.all"
  # count only offerable units outside SKIP_FAMILIES (env, else master/fleet/fleet.env, as family_react): 13:50 on 2026-12-01 fired on 541
  # offerable, 193 of them "Can one NOT gate shorten edge detection" (skipped by the collector); no board.json: desk/stats as before
  nsk=$(python3 -I -c 'import json, re, sys; sys.path.insert(0, sys.argv[1]); import family_react as fr; rx = fr.skip_families()
print(sum(1 for g in json.load(open(sys.argv[2])).get("gaps") or [] if g.get("offerable") is True and not (rx and re.search(rx, g.get("title") or ""))))' "$T" "$L/board.json" 2>/dev/null)
  [ "${nsk:-$off}" -gt 500 ] && [ -e "$ba" ] && [ ! -s "$ba" ] && [ -n "$(find "$L/board/board.hist" -mmin +15 2>/dev/null)" ] \
    && alert board-blind "desk offers $off units (${nsk:-?} outside SKIP_FAMILIES) but board.all is empty and board.hist is 15+ min old: board_watch.py misses the family?"
fi
exit 0
