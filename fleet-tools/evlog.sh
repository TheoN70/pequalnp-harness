#!/usr/bin/env bash
# evlog.sh: master/leases/events.log with dates (Orchestrator 2026-11-30: Master, Scout and Orchestrator all counted lines from other
# days, since the log has HH:MM:SS only and spans several days). Read-only; events.log's own format stays as it is (grab.sh and the
# dashboard read it). Count and filter with this, not with a raw grep on times.
#   evlog.sh [--since 'YYYY-MM-DD HH:MM'] [--until 'YYYY-MM-DD HH:MM'] [--file F]     prints "YYYY-MM-DD HH:MM:SS <the line>"
#   evlog.sh --demo
# Dates: walking the file, the day goes up when the clock goes back by more than 1 h (seconds back are out-of-order writes
# of parallel jobs, not a new day); the last line's date is the file's mtime date (UTC). A day with no line at all is not seen
# (no event for 24 h). Lines without a leading HH:MM:SS take the date and time of the line before. A line starting with an ISO
# timestamp (Master's `2026-12-03T06:49:46Z NOTE ...`) keeps its own date and time and is printed in the same form as the others.
set -u
T=$(dirname "$(readlink -f "$0")"); F=$(dirname "$T")/master/leases/events.log; since=; until=
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); f=$d/events.log
  printf '%s\n' "23:58:10 LEASED auto1 L-meta-1" "23:59:59 AUTO-START auto1 L-meta-1" "00:00:05 AUTO-SUBMITTED auto1 L-meta-1" \
    "00:00:02 RELEASED normal L-meta-2 other" "  a continuation line" "2026-11-29T00:00:03Z NOTE iso line" "12:00:00 LEASED auto2 L-meta-3" "01:00:00 LEASED auto3 L-meta-4" > "$f"
  touch -d '2026-11-30 01:00:30 UTC' "$f"
  out=$("$0" --file "$f"); ok=1
  want="2026-11-28 23:58:10 LEASED auto1 L-meta-1
2026-11-28 23:59:59 AUTO-START auto1 L-meta-1
2026-11-29 00:00:05 AUTO-SUBMITTED auto1 L-meta-1
2026-11-29 00:00:02 RELEASED normal L-meta-2 other
2026-11-29 00:00:02   a continuation line
2026-11-29 00:00:03 NOTE iso line
2026-11-29 12:00:00 LEASED auto2 L-meta-3
2026-11-30 01:00:00 LEASED auto3 L-meta-4"
  [ "$out" = "$want" ] || { ok=0; echo "$out"; }
  [ "$("$0" --file "$f" --since '2026-11-29 00:00' --until '2026-11-29 23:59' | wc -l)" = 5 ] || ok=0   # 00:00:05 .. 12:00:00, the ISO note included
  [ "$("$0" --file "$f" --since '2026-11-30 00:00' | grep -c L-meta-4)" = 1 ] || ok=0
  rm -rf "$d"; [ $ok = 1 ] && { echo "evlog demo ok"; exit 0; }; echo "evlog demo FAILED"; exit 1
fi
while [ $# -gt 0 ]; do case $1 in --since) since=$2; shift 2;; --until) until=$2; shift 2;; --file) F=$2; shift 2;; *) echo "usage: evlog.sh [--since 'YYYY-MM-DD HH:MM'] [--until ...] [--file F] | --demo" >&2; exit 2;; esac; done
python3 -I - "$F" "$since" "$until" <<'PY'
import datetime, os, re, sys
f, since, until = sys.argv[1:4]
L = open(f, errors="replace").read().splitlines()
sec = lambda t: int(t[:2]) * 3600 + int(t[3:5]) * 60 + int(t[6:8])
day, prev, days, times, isod = 0, None, [], [], []
for l in L:
    iso = re.match(r"(\d{4}-\d\d-\d\d)T(\d\d:\d\d:\d\d)Z (.*)", l)
    if iso:
        times.append(iso[2]); days.append(day); isod.append((iso[1], iso[3])); continue
    isod.append(None)
    m = re.match(r"(\d\d:\d\d:\d\d)( |$)", l)
    if m:
        s = sec(m[1])
        if prev is not None and s < prev - 3600: day += 1
        prev = s; times.append(m[1])
    else: times.append(times[-1] if times else "00:00:00")
    days.append(day)
last = datetime.datetime.fromtimestamp(os.path.getmtime(f), datetime.timezone.utc).date()
out = sys.stdout
for l, dd, t, io in zip(L, days, times, isod):
    stamp = "%s %s" % (io[0] if io else last - datetime.timedelta(days=day - dd), t)
    if since and stamp < since: continue
    if until and stamp[:len(until)] > until: continue
    out.write("%s %s\n" % (stamp[:10], "%s %s" % (t, io[1]) if io else l if re.match(r"\d\d:\d\d:\d\d", l) else "%s %s" % (t, l)))
PY
