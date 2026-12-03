# wake_wait.sh (sourced by board_loop.sh; `bash wake_wait.sh --demo` self-check). Harness2 2026-12-03, Orchestrator / Scout: the 06:30 twonot batch was seen late.
# wake_wait <seconds> <epoch of the last desk/board read>: waits up to <seconds>, polling desk/stats (allowed to every session) every
# WAKE_POLL_S (10) s; when offerable_now has risen by >= WAKE_JUMP (5) since the first poll it returns at once, but never before the
# last board read + 61 s (the owner's one-board-read-a-minute rule holds strictly: the caller reads the board right after). A 429 on
# stats stops the polls for the rest of this wait (plain sleep). grab.sh polls the same endpoint every 60 s on its own: this adds 6 a minute.
wake_wait() {
  local end=$(( $(date +%s) + $1 )) lr=$2 base= cur s code now nopoll= jump=
  while now=$(date +%s); [ "$now" -lt "$end" ]; do
    if [ -z "$nopoll" ]; then
      s=$(curl -s --max-time 8 -w '\n%{http_code}' https://pequalnp.com/desk/stats 2>/dev/null); code=${s##*$'\n'}
      if [ "$code" = 429 ]; then nopoll=1; echo "BACKOFF $(date -u +%T) stats 429, no wake polls this wait"
      else cur=$(printf '%s' "${s%$'\n'*}" | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["offerable_now"])' 2>/dev/null)
        if [ -n "$cur" ]; then [ -n "$base" ] || base=$cur; [ $((cur - base)) -ge "${WAKE_JUMP:-5}" ] && jump=1; fi
      fi
    fi
    if [ -n "$jump" ]; then now=$(date +%s); [ "$now" -lt $((lr + 61)) ] && sleep $((lr + 61 - now)); echo "WAKE $(date -u +%T) offerable_now $base -> $cur, board read $(( $(date +%s) - lr )) s after the last"; return 0; fi
    now=$(date +%s); s=${WAKE_POLL_S:-10}; [ $((end - now)) -lt "$s" ] && s=$((end - now)); [ "$s" -gt 0 ] && sleep "$s"
  done
}
if [ "${1:-}" = --demo ]; then
  d=$(mktemp -d); ok=1; mkdir "$d/bin"; n=$d/n; echo 0 > $n
  cat > "$d/bin/curl" <<'C'
#!/bin/bash
i=$(( $(cat $N) + 1 )); echo $i > $N
if [ -n "${RATE:-}" ]; then printf '{}\n429'; else printf '{"offerable_now": %d}\n200' $(( 100 + (i >= ${JUMP_AT:-99} ? 7 : 0) )); fi
C
  chmod +x "$d/bin/curl"; export PATH="$d/bin:$PATH" N=$n WAKE_POLL_S=1
  # jump at the 3rd poll, last read 1 s ago: waits for the 61 s floor
  t=$(date +%s); out=$(JUMP_AT=3 wake_wait 120 $((t - 58))); e=$(( $(date +%s) - t )); [ "$e" -ge 3 ] && [ "$e" -le 5 ] && echo "$out" | grep -q "^WAKE" || { ok=0; echo "jump: $e s: $out"; }
  # no jump: runs the whole wait
  echo 0 > $n; t=$(date +%s); out=$(wake_wait 3 $t); e=$(( $(date +%s) - t )); [ "$e" -ge 3 ] && [ "$e" -le 4 ] && [ -z "$out" ] || { ok=0; echo "nojump: $e s: $out"; }
  # 429: no polling after the first, plain wait
  echo 0 > $n; t=$(date +%s); out=$(RATE=1 wake_wait 3 $t); [ "$(cat $n)" = 1 ] && echo "$out" | grep -q BACKOFF || { ok=0; echo "429: $(cat $n) polls: $out"; }
  rm -rf "$d"; [ $ok = 1 ] && { echo "wake_wait demo ok"; exit 0; }; echo "wake_wait demo FAILED"; exit 1
fi
