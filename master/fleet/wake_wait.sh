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

# Wave mode (Harness2 2026-12-03, owner's yes relayed by Orchestrator: desk/board every 20 s during waves only, else once a minute, back to
# once a minute at the first 429; live only after Master has the owner's word in its own chat). A wave is on while a covered unit that was new
# on a board read (board.hist grew) was seen in the last WAVE_WIN_S (600) s. State in $S (board dir): wave.last, wavefast, boardslow.until.
#   wave_mode <new covered ids this read> <now>   sets WF (1 = fast floor) and BF (the floor, never under 20 s); logs WAVE-FAST on / off
#   fast_wait <epoch of this board read>          sleeps until read + BF: reads stay >= BF s apart (20 s floor, hard-coded minimum)
#   board_429 <now>                               the board answered 429: 61 s floor for BOARD_SLOW_S (1800) s
#   due <name>                                    true at most once per 55 s per name: the minute jobs of the loop (family_react, box_auto) keep their rate
# WAVE_FAST=0 in fleet.env switches it off.
wave_mode() {
  local new=$1 now=$2 old last slow why
  BF=${BOARD_FAST_S:-20}; [ "$BF" -ge 20 ] 2>/dev/null || BF=20
  [ "$new" -gt 0 ] && echo "$now" > "$S/wave.last"
  last=$(cat "$S/wave.last" 2>/dev/null || echo 0); slow=$(cat "$S/boardslow.until" 2>/dev/null || echo 0); old=$(cat "$S/wavefast" 2>/dev/null || echo 0)
  WF=0; why="no new covered unit for ${WAVE_WIN_S:-600} s"
  if [ "${WAVE_FAST:-1}" = 0 ]; then why="WAVE_FAST=0"
  elif [ "$now" -lt "$slow" ]; then why="desk/board 429, 61 s floor until $(date -u -d "@$slow" +%T)"
  elif [ $((now - last)) -lt "${WAVE_WIN_S:-600}" ]; then WF=1; why="covered unit seen $((now - last)) s ago, floor ${BF} s"; fi
  [ "$WF" = "$old" ] || { echo "WAVE-FAST $([ "$WF" = 1 ] && echo on || echo off) $(date -u +%T) ($why)"; echo "$WF" > "$S/wavefast"; }
  return 0
}
fast_wait() { local d=$(( $1 + ${BF:-20} - $(date +%s) )); [ "$d" -gt 0 ] && sleep "$d"; return 0; }
board_429() { echo $(( $1 + ${BOARD_SLOW_S:-1800} )) > "$S/boardslow.until"; echo "WAVE-FAST off $(date -u +%T) (desk/board 429: 61 s floor for ${BOARD_SLOW_S:-1800} s)"; echo 0 > "$S/wavefast"; }
due() { local now l; now=$(date +%s); l=$(cat "$S/$1.at" 2>/dev/null || echo 0); [ $((now - l)) -ge 55 ] && echo "$now" > "$S/$1.at"; }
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
  # wave mode
  S=$d; unset WAVE_FAST; wave_mode 0 1000; [ "$WF" = 0 ] || { ok=0; echo "wave idle"; }
  wave_mode 2 1000 > $d/o1; [ "$WF" = 1 ] && grep -q "WAVE-FAST on" $d/o1 && [ "$BF" = 20 ] || { ok=0; echo "wave on: $WF $(cat $d/o1)"; }
  wave_mode 0 1300 > $d/o2; [ "$WF" = 1 ] && [ ! -s $d/o2 ] || { ok=0; echo "wave stays on 300 s"; }
  wave_mode 0 1601 > $d/o3; [ "$WF" = 0 ] && grep -q "WAVE-FAST off" $d/o3 || { ok=0; echo "wave off after 600 s: $WF"; }
  wave_mode 1 2000 > /dev/null; [ "$WF" = 1 ] || ok=0; board_429 2001 > $d/o4; grep -q "WAVE-FAST off" $d/o4 || ok=0
  wave_mode 1 2002 > /dev/null; [ "$WF" = 0 ] || { ok=0; echo "429 back-off"; }; wave_mode 1 $((2001 + 1800)) > /dev/null; [ "$WF" = 1 ] || { ok=0; echo "back after 30 min"; }
  BOARD_FAST_S=5 wave_mode 1 5000 > /dev/null; [ "$BF" = 20 ] || { ok=0; echo "floor clamp: $BF"; }
  WAVE_FAST=0 wave_mode 1 6000 > /dev/null; [ "$WF" = 0 ] || ok=0; unset WAVE_FAST
  t=$(date +%s); BF=3 fast_wait $t; e=$(( $(date +%s) - t )); [ "$e" -ge 3 ] && [ "$e" -le 4 ] || { ok=0; echo "fast_wait $e s"; }
  rm -f $d/react.at; due react && ! due react || { ok=0; echo "due"; }
  rm -rf "$d"; [ $ok = 1 ] && { echo "wake_wait demo ok"; exit 0; }; echo "wake_wait demo FAILED"; exit 1
fi
