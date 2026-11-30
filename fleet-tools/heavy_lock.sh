#!/bin/bash
# Local Lean check locks (Orchestrator 2026-11-29, wave #3: Table 2 checks ran 2 at a time, ~48 units/h locally).
# Sourced by autosolve.sh; `bash heavy_lock.sh --demo` is the self-check.
#
#   heavy_mid_acquire   a 100-300 KB check (Table 2, value M <= 11; 3.6-4.5 GB): one of heavy.c1..c<HEAVY_MID_MAX> (7),
#                       c2 and up only while MemAvailable >= HEAVY_RESERVE_G (4) + HEAVY_MID_G (4) GB and pnpfleet.slice
#                       has HEAVY_MID_G of room under CAPMEM_FLEET_MAX (20G); then heavy.lock SHARED.
#   heavy_big_acquire   a > 300 KB check (value M = 12, one-NOT M = 15: 7-11 GB): heavy.gate then heavy.lock EXCLUSIVE,
#                       so it runs alone; while it waits on the gate no new mid check starts (no starvation in a wave).
#   heavy_polite_acquire  a big check that must not hold up a wave (Table 2 M = 14, ~10-12 min alone; Orchestrator 2026-11-30):
#                       waits until no heavy.c* slot is held and master/leases/board/board.cand has < 5 lines (re-tested every
#                       HEAVY_POLL_S), at most POLITE_MAX_S (1800) s, then heavy_big_acquire (a mid check that slips in between
#                       only makes it wait on heavy.lock exclusive). Scratch fd 15.
#   heavy_release       drops whatever this shell holds.
# Every other heavy.lock user (sol_fit / onenot local compiles, gen_common, n2_triage) keeps `flock heavy.lock` =
# exclusive, so it also excludes the mid checks (before this, c1/c2 holders never took heavy.lock: an 11 GB M = 12 check
# could run beside two Table 2 checks and fill the 20G slice).
# Charges (Harness4 2026-11-30, measured on live checks, RssAnon vs RssFile per lean at 1 s): ~2.66 GB of a check's RSS is
# mapped oleans (page cache, shared, counted once in the slice); the private part is 1.07 GB (value7 k = 10), 1.33-1.39 GB
# (k = 11), box peaks minus 2.66 GB <= 2.6 GB for k <= 11: HEAVY_MID_G 4 (was 6), HEAVY_MID_MAX 5 (was 3), 6 after a clean hour (20 min at 5: slice <= 10.0 GB), 7 after a clean hour at 6 (MemAvailable >= 9.8 GB, slice <= 12.2 GB). autosolve still
# charges a k = 11 value file 7 (HEAVY_MID_G=7, chk_m 7G); k = 12 stays big and alone (private 4.9-12.3 GB measured).
# Fds: 12 = c-slot, 13 = heavy.lock, 14 = heavy.gate (autosolve uses 4-7).
HEAVY_DIR=${HEAVY_DIR:-$(dirname "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")")/master}

heavy_room() {   # 0 when one more mid check fits in memory
  local need=$(( (${HEAVY_RESERVE_G:-4} + ${HEAVY_MID_G:-4}) * 1048576 )) av sl max u
  av=${HEAVY_FAKE_AVAIL_KB:-$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)}
  [ "$av" -ge "$need" ] || return 1
  u=$(id -u); sl=${HEAVY_FAKE_SLICE_KB:-}
  [ -n "$sl" ] || { sl=$(cat "/sys/fs/cgroup/user.slice/user-$u.slice/user@$u.service/pnpfleet.slice/memory.current" 2>/dev/null) && sl=$(( sl / 1024 )); }
  [ -n "$sl" ] || return 0
  max=${CAPMEM_FLEET_MAX:-20G}; max=$(( ${max%G} * 1048576 ))
  [ $(( sl + ${HEAVY_MID_G:-4} * 1048576 )) -le "$max" ]
}

heavy_mid_acquire() {
  local c n=${HEAVY_MID_MAX:-7} w=0 t0=$SECONDS
  while :; do
    for c in $(seq 1 "$n"); do
      [ "$c" -gt 1 ] && ! heavy_room && break
      exec 12>"$HEAVY_DIR/heavy.c$c.lock"; flock -n 12 && { HEAVY_SLOT=c$c; break 2; }; exec 12>&-
    done
    [ "$w" = 0 ] && echo "heavy: all mid check slots busy or no memory for another, waiting" >&2
    sleep "${HEAVY_POLL_S:-5}"; w=$((w + 1))
  done
  # a big check waiting holds heavy.gate: pass it before taking heavy.lock shared
  exec 14>"$HEAVY_DIR/heavy.gate"; flock -s 14; flock -u 14; exec 14>&-
  exec 13>"$HEAVY_DIR/heavy.lock"; flock -s 13
  echo "heavy: mid check slot $HEAVY_SLOT after $(( SECONDS - t0 ))s" >&2
}

heavy_big_acquire() {
  exec 14>"$HEAVY_DIR/heavy.gate"; flock -x 14
  exec 13>"$HEAVY_DIR/heavy.lock"; flock -x 13
  HEAVY_SLOT=big; echo "heavy: big check, heavy.lock exclusive" >&2
}

heavy_quiet() {   # 0 when no mid check slot is held and the board offers < 5 covered units
  local c f=${HEAVY_CAND:-$HEAVY_DIR/leases/board/board.cand}
  [ -f "$f" ] && [ "$(wc -l < "$f")" -ge 5 ] && return 1
  for c in $(seq 1 "${HEAVY_MID_MAX:-7}"); do
    exec 15>"$HEAVY_DIR/heavy.c$c.lock"; flock -n 15 || { exec 15>&-; return 1; }; flock -u 15; exec 15>&-
  done
}

heavy_polite_acquire() {
  local t0=$SECONDS w=0
  until heavy_quiet; do
    [ "$w" = 0 ] && echo "heavy: polite big check, waiting for the mid queue / board.cand < 5" >&2; w=1
    [ $(( SECONDS - t0 )) -ge "${POLITE_MAX_S:-1800}" ] && { echo "heavy: polite wait over ${POLITE_MAX_S:-1800}s, taking the gate" >&2; break; }
    sleep "${HEAVY_POLL_S:-5}"
  done
  heavy_big_acquire
}

heavy_release() {
  local fd; for fd in 12 13 14; do { flock -u $fd; eval "exec $fd>&-"; } 2>/dev/null; done; HEAVY_SLOT=
}

if [ "${BASH_SOURCE[0]}" = "$0" ] && [ "$1" = "--demo" ]; then
  D=$(mktemp -d); export HEAVY_DIR=$D HEAVY_POLL_S=0.2 HEAVY_FAKE_SLICE_KB=0; L=$D/log; fail=0
  job() { (  # $1 name, $2 mid|big, $3 seconds held
    case $2 in big) heavy_big_acquire 2>/dev/null;; polite) heavy_polite_acquire 2>/dev/null;; *) heavy_mid_acquire 2>/dev/null;; esac
    echo "$(date +%s.%N) start $1" >> "$L"; sleep "$3"; echo "$(date +%s.%N) end $1" >> "$L"; heavy_release ) & }
  peak() { sort -n "$L" | awk '{n += ($2 == "start") ? 1 : -1; if (n > m) m = n} END {print m + 0}'; }
  # 1) plenty of memory: 8 mid checks, at most 7 at once
  export HEAVY_FAKE_AVAIL_KB=$((20 * 1048576)); : > "$L"
  for i in 1 2 3 4 5 6 7 8; do job m$i mid 1; done; wait
  p=$(peak); [ "$p" = 7 ] && echo "ok   8 mid checks, 20 GB free: $p at once" || { echo "FAIL mid peak $p (want 7)"; fail=1; }
  # 2) 7 GB free (< reserve 4 + charge 4): c2.. closed, one at a time
  export HEAVY_FAKE_AVAIL_KB=$((7 * 1048576)); : > "$L"
  for i in 1 2 3; do job m$i mid 0.5; done; wait
  p=$(peak); [ "$p" = 1 ] && echo "ok   3 mid checks, 7 GB free: $p at once" || { echo "FAIL low-memory peak $p (want 1)"; fail=1; }
  # 3) slice nearly full (17 GB used of 20, a 4 GB charge does not fit): one at a time
  export HEAVY_FAKE_AVAIL_KB=$((20 * 1048576)) HEAVY_FAKE_SLICE_KB=$((17 * 1048576)); : > "$L"
  for i in 1 2; do job m$i mid 0.5; done; wait
  p=$(peak); [ "$p" = 1 ] && echo "ok   2 mid checks, slice 17G used: $p at once" || { echo "FAIL slice peak $p (want 1)"; fail=1; }
  export HEAVY_FAKE_SLICE_KB=0
  # 4) a big check alone, and not starved by a stream of mids
  : > "$L"; job m1 mid 1; job m2 mid 1; sleep 0.3; job B big 1; sleep 0.3
  for i in 3 4 5; do job m$i mid 1; done; wait
  bs=$(awk '$3=="B" && $2=="start"{print $1}' "$L"); be=$(awk '$3=="B" && $2=="end"{print $1}' "$L")
  over=$(awk -v s="$bs" -v e="$be" '$3!="B" && $1>s && $1<e' "$L" | wc -l)
  first=$(awk '$2=="start" && $3 ~ /^m[345]$/{print $1}' "$L" | sort -n | head -1)
  [ "$over" = 0 ] && echo "ok   big check ran alone" || { echo "FAIL big overlapped ($over events)"; fail=1; }
  awk -v b="$bs" -v f="$first" 'BEGIN{exit !(b < f)}' && echo "ok   big check started before the mids queued behind it" || { echo "FAIL big starved"; fail=1; }
  # 5) an exclusive `flock heavy.lock` user (generator compile) excludes mid checks
  : > "$L"; ( flock "$D/heavy.lock" sh -c "echo \$(date +%s.%N) start G >> $L; sleep 1; echo \$(date +%s.%N) end G >> $L" ) & sleep 0.2
  job m1 mid 0.3; wait
  ms=$(awk '$3=="m1" && $2=="start"{print $1}' "$L"); ge=$(awk '$3=="G" && $2=="end"{print $1}' "$L")
  awk -v m="$ms" -v g="$ge" 'BEGIN{exit !(m >= g)}' && echo "ok   generator's exclusive heavy.lock excludes mid checks" || { echo "FAIL mid ran inside an exclusive heavy.lock"; fail=1; }
  # 6) a polite big check (Table 2 M = 14) waits for the running mid check, then runs alone
  : > "$L"; job m1 mid 1; sleep 0.3; job P polite 0.5; wait
  ps=$(awk '$3=="P" && $2=="start"{print $1}' "$L"); me=$(awk '$3=="m1" && $2=="end"{print $1}' "$L")
  awk -v p="$ps" -v m="$me" 'BEGIN{exit !(p >= m)}' && echo "ok   polite check waited for the mid check" || { echo "FAIL polite ran beside a mid check"; fail=1; }
  # 7) board.cand >= 5 holds it back, POLITE_MAX_S ends the wait
  export HEAVY_CAND=$D/cand; seq 5 > "$HEAVY_CAND"; : > "$L"; t0=$(date +%s.%N)
  POLITE_MAX_S=2 job P polite 0.2; wait; ps=$(awk '$3=="P" && $2=="start"{print $1}' "$L")
  awk -v p="$ps" -v t="$t0" 'BEGIN{exit !(p - t >= 1)}' && echo "ok   polite check held back by board.cand >= 5, then POLITE_MAX_S" || { echo "FAIL polite ignored board.cand"; fail=1; }
  rm -rf "$D"; [ $fail = 0 ] && echo "heavy_lock demo: all ok"; exit $fail
fi
