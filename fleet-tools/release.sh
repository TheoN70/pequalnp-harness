#!/usr/bin/env bash
# Usage (from a lane worktree): release.sh <id> <reason> [blocker ids...]
# Releases the step with tools/pnp.sh, then records the verdict in master/verdicts.txt so grab.sh hands
# back any re-offered copy at once, without a lane re-triaging it.
# missing_lemma: name the open steps it waits on (e.g. release.sh L-meta-612 missing_lemma L-meta-1900);
# grab.sh then lets the step through again once every blocker is merged.
# exhausted / rechecked: the extra argument is the sha256 pnp.sh expects, not a blocker.
set -euo pipefail
H="$(dirname "$(readlink -f "$0")")/../master"; V="$H/verdicts.txt"
# L-lib / L-pcx gate (Orchestrator 2026-11-28: L-lib 1416, 1469 released at ~6 min, then merged by others; first L-pcx PR
# #61638 took Fable 25 min + extension): an L-lib or L-pcx unit leased < 20 min
# ago is refused unless statement_seems_false, or PNP_FORCE_RELEASE=1 with the why in PNP_FORCE_NOTE
too_early() {   # <id> <events.log> [now HH:MM:SS UTC]: exit 0 when its last LEASED line is under 20 min old (log is UTC, no date)
  local t; t=$(grep -E "^[0-9:]{8} LEASED [^ ]+ $1( |$)" "$2" 2>/dev/null | tail -1 | cut -c1-8); [ -n "$t" ] || return 1
  local s n; s=$(date -u -d "$t" +%s); n=$(date -u -d "${3:-$(date -u +%T)}" +%s); [ "$n" -ge "$s" ] || n=$((n + 86400))
  [ $((n - s)) -lt 1200 ]
}
if [ "${1:-}" = --demo ]; then   # self-check
  e=$(mktemp); printf '10:00:00 LEASED normal2 L-lib-7 {}\n23:55:00 LEASED normal3 L-lib-8 {}\n10:00:00 LEASED normal4 L-pcx-9 {}\n' > "$e"
  too_early L-lib-7 "$e" 10:06:00 && ! too_early L-lib-7 "$e" 10:25:00 && too_early L-lib-8 "$e" 00:05:00 && ! too_early L-lib-9 "$e" 10:06:00 && too_early L-pcx-9 "$e" 10:10:00 && ! too_early L-pcx-9 "$e" 10:21:00 \
    && echo "release.sh demo ok"; rc=$?; rm -f "$e"; exit $rc
fi
id=${1:?step id}; reason=${2:?reason}; shift 2
if [[ $id == L-lib-* || $id == L-pcx-* ]] && [ "$reason" != statement_seems_false ] && too_early "$id" "$H/leases/events.log" \
   && ! { [ "${PNP_FORCE_RELEASE:-}" = 1 ] && [ -n "${PNP_FORCE_NOTE:-}" ]; }; then
  echo "refused: $id was leased under 20 min ago; keep working (lane rule 3a). Override: PNP_FORCE_RELEASE=1 PNP_FORCE_NOTE='why'" >&2; exit 3
fi
[ -n "${PNP_FORCE_NOTE:-}" ] && echo "forced release of $id: $PNP_FORCE_NOTE" >&2
case "$reason" in
  exhausted|rechecked) tools/pnp.sh release "$id" "$reason" "$@"; exit;;   # re-check steps: no verdict to keep
esac
tools/pnp.sh release "$id" "$reason"; echo
# the verdict is the lane's judgment, kept even if the desk refused the release (grab.sh uses it only on re-offers)
# a newer verdict for the same id replaces the old one; the lock keeps concurrent lanes and Master from losing lines
( flock 7
  grep -v "^$id " "$V" > "$V.tmp" || true
  st=; [ "$reason" = out_of_time ] && st=" @$(date +%s)"   # age for grab.sh's recent_oot (24 h rule, Orchestrator 2026-11-29)
  echo "$id $reason${*:+ $*}$st" >> "$V.tmp" && mv "$V.tmp" "$V"
) 7>"$V.lock"
echo "verdict recorded: $id $reason${*:+ $*}"
