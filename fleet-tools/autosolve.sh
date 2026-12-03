#!/usr/bin/env bash
# Solve, check and submit one leased circuit unit with no LLM: two-lit, HasCircuitSize (upper/search), true RepSizeAtMost.
#   autosolve.sh <lease.json> [worktree] [--dry]
# lease.json: Master's leases/<id>.json (the lease Master holds). worktree: default the first free of
# $PENP/pequalnp-auto1..AUTO_PAR (default 7, one run per worktree), made like a lane's. At most SAT_PAR (3) circsat
# searches at once across runs (autosolve.py, lock files $PENP/pequalnp-sat<i>.lock); sketch and lsr need no slot.
# Steps: install the lease (take_lease.py); the desk's sketch if it fits in k, else circsat on 1 `slots` core, under
# capmem, at most AUTOSOLVE_S seconds (120; past it the lane takes over); circuit2lean.py; tools/pnp.sh check; tools/pnp.sh submit (PNP_MODEL set).
# --dry: compile the file with `lake build <module>` instead of check + submit, then restore the worktree (for tests).
# Exit 0 submitted (or compiled, --dry); 1 Lean check or submit failed; 2 no circuit found (time out, no free core or
# worktree); 3 family not recognised; 4 circsat UNSAT: no circuit within the bound (statement false); 5 unit already on main.
# ponytail: a named worktree waits for its lock (30 min); the default pool takes a free one or exits 2 when all are busy.
set -u
echo "autosolve $* start $(date -u +%T) on $(hostname)" >&2   # an empty auto log can no longer hide where it stopped
# heavy <mem> <timeout> <inputs,> <outputs,> <cmd...>: on the remote box when master/leases/box (or PNP_BOX) is set (rrun.sh:
# the lease JSON goes without its lease id), locally under taskset + capmem when the box is unset or unreachable (rc 76)
heavy() { local m=$1 t=$2 i=$3 o=$4; shift 4
  if [ -z "${LOCAL_ONLY:-}" ]; then "$T/rrun.sh" -m "$m" -t "$t" -i "$i" -o "$o" -- "$@"; local r=$?; [ $r = 76 ] || return $r; fi
  if [ -n "${core:-}" ]; then taskset -c "$core" "$T/capmem" -m "$m" -t "$t" "$@"; else "$T/capmem" -m "$m" -t "$t" "$@"; fi; }
T=$(dirname "$(readlink -f "$0")"); PENP=$(dirname "$(dirname "$T")")
# box_need <route>: a route that only runs on the box found it down: box_wait.sh writes master/leases/box.need (box_auto.sh
# starts the box) and waits up to BOX_NEED_WAIT_S (360) s; up: PNP_BOX set (Orchestrator 2026-11-30: 49225 released rc 2, box off)
box_need() { [ -s "$PENP/master/leases/box" ] && [ -z "${PNP_BOX:-}" ] && [ -z "${LOCAL_ONLY:-}" ] || return 1
  "$T/box_wait.sh" "$id" "$1" && "$T/rrun.sh" -- true && export PNP_BOX=$(cat "$PENP/master/leases/box"); }
lease=${1:?usage: autosolve.sh <lease.json> [worktree] [--dry]}; wt=${2:-}; dry=${3:-}
[ "$wt" = --dry ] && { wt=; dry=--dry; }
lease=$(readlink -f "$lease")   # absolute: rrun.sh runs it from the same path on the box
# The narrow unleased path (owner 2026-12-01, fleet-tools/unleased.sh): a JSON from unleased.py --lease ("unleased": true, empty
# lease id) runs only with UNLEASED=1, and UNLEASED=1 runs only such a JSON; it then submits --unleased after unleased.py --confirm
ul=$(python3 -I -c 'import json,sys; print(1 if json.load(open(sys.argv[1])).get("unleased") is True else 0)' "$lease" 2>/dev/null)
[ "${ul:-0}" = "${UNLEASED:-0}" ] || { echo "unleased JSON and UNLEASED=${UNLEASED:-0} disagree: refused (unleased path: fleet-tools/unleased.sh only)" >&2; exit 3; }
export PNP_MODEL=${PNP_MODEL:-claude-sonnet-5-5}
fr=$(df -BG --output=avail / | tail -1 | tr -dc 0-9); [ "$fr" -ge "${DISK_MIN_G:-10}" ] || { echo "$(date -u +%FT%TZ) DISK-LOW ${fr}G free: autosolve refused" >> "$PENP/master/leases/disk-low.log"; echo "only ${fr} GB free on /: refused (DISK_MIN_G)" >&2; exit 75; }
ma=$(awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo); [ "$ma" -ge "${RAM_MIN_G:-4}" ] || { echo "$(date -u +%FT%TZ) RAM-LOW ${ma}G available: autosolve refused" >> "$PENP/master/leases/disk-low.log"; echo "only ${ma} GB RAM available: refused (RAM_MIN_G)" >&2; exit 75; }
# the unit's shape from its statement (size_dispatch.py, owner 2026-11-30): routes below match the shape OR the title (titles get
# renamed; the shape does not); "unknown" falls through to the title tests and autosolve.py as before
rt=$(python3 -I "$T/size_dispatch.py" "$lease" 2>/dev/null); echo "${rt:-ROUTE ? (size_dispatch failed)}" >&2
route=$(echo "$rt" | awk '{print $2}'); rn=$(echo "$rt" | grep -oP " n=\K\S+"); rtab=$(echo "$rt" | grep -oP " table=\K\S+"); rex=$(echo "$rt" | grep -oP " extra=\K\S+")
export SLOTS_RANGE=${SLOTS_RANGE:-0-13}   # Orchestrator 2026-11-27: all 14 cores while no Research runs (0-7 when one holds 8-13)
if [ -n "$wt" ]; then exec 7>"$wt.lock"; flock -w 1800 7 || { echo "worktree busy for 30 min" >&2; exit 2; }
else
  box=; [ -z "${LOCAL_ONLY:-}" ] && RRUN_NOSYNC=1 "$T/rrun.sh" -- true 2>/dev/null && box=1   # searches on the box: 12 runs, else 7
  # box up: 24 worktrees = auto1-20 + hold1-4 (Master 2026-11-30 15:38: 2 hold-slot leases lost, no worktree); box down: 7
  for i in $(seq 1 "${AUTO_PAR:-$([ -n "$box" ] && echo 24 || echo 7)}"); do wt=$PENP/pequalnp-auto$i; exec 7>"$wt.lock"; flock -n 7 && break; wt=; done
  [ -n "$wt" ] || { echo "all autosolve worktrees busy" >&2; exit 2; }
fi
if [ ! -d "$wt" ]; then
  git -C "$PENP/pequalnp-proofs" worktree add -q --no-checkout --detach "$wt" upstream/main || { echo "worktree add $wt failed" >&2; exit 1; }
  mkdir -p "$wt/lean/.lake"; ln -s "$PENP/pequalnp-proofs/lean/.lake/packages" "$wt/lean/.lake/packages"
fi
# parallel runs share the refs: one fetch at a time; skipped when one ran < AUTO_FETCH_S (20) s ago (Harness2 2026-12-03: 2.4 s each, serial under the lock;
# pnp.sh submit fetches again before the PR, so a ref 20 s old only affects the merged-skip / twin checks)
fs=$PENP/master/leases/board/upstream.fetch
[ $(( $(date +%s) - $(stat -c %Y "$fs" 2>/dev/null || echo 0) )) -lt "${AUTO_FETCH_S:-20}" ] || { flock "$PENP/pequalnp-fetch.lock" git -C "$wt" fetch -q upstream && touch "$fs"; }
echo "PHASE worktree+fetch ${SECONDS}s"
git -C "$wt" checkout -q -f --detach upstream/main || { echo "checkout in $wt failed" >&2; exit 1; }
git -C "$wt" clean -fdq lean/PEqualNP/Outside   # skeletons left by an earlier failed unit
python3 -I "$T/sparse_wt.py" "$wt" "$lease" || { echo "sparse checkout of $wt failed" >&2; exit 1; }   # owner 2026-11-29: no Outside/ (3.8 GB) but the unit and its imports
# a value step (kind value) has no file until k is chosen: installed as `tools/pnp.sh next` does (file / module / value dropped);
# `tools/pnp.sh value <id> <k>` writes it below. Only the six-input "least circuit size" family has a generator (value6_gen.py).
vstep=$(python3 -I -c 'import json,sys; g=json.load(open(sys.argv[1]))["gap"]; print(g["id"] if g.get("kind") == "value" else "")' "$lease")
if [ -n "$vstep" ]; then
  id=$vstep
  python3 -I -c 'import json,re,sys; g=json.load(open(sys.argv[1]))["gap"]; sys.exit(0 if re.fullmatch(r"The (six|7)-input function with table [0-9]+ has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", g.get("title", "")) else 3)' "$lease" || { [ "$route" = value ] && { [ "$rn" = 6 ] || [ "$rn" = 7 ]; }; } || [ "$route" = value-rep ] || [ "$route" = value-rep-not ] || { echo "$id: value step of another family" >&2; exit 3; }
  mkdir -p "$wt/.pnp"; python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); [d["gap"].pop(k, None) for k in ("file", "module", "value")]; json.dump(d, open(sys.argv[2], "w"), indent=1)' "$lease" "$wt/.pnp/$id.json"
else
read -r id file mod < <(python3 -I -c 'import json,sys; g=json.load(open(sys.argv[1]))["gap"]; print(g["id"], g["file"], g["module"])' "$lease") || { echo "lease JSON unreadable: $lease" >&2; exit 3; }
out=$(PNP_UNLEASED=${UNLEASED:-0} python3 -I "$T/take_lease.py" "$lease" "$wt" 2>&1) || { echo "take_lease failed in $wt: $out" >&2; exit 1; }
case $out in *"ALREADY EXISTED"*) [ -z "$dry" ] && { echo "$id is already on main" >&2; exit 5; } ;; esac
fi
w=0; until core=$("$T/slots" 1 2>/dev/null) || [ -n "${box:-}" ]; do   # box up: the search runs there, no local core needed   # a full machine (Research) gets CORE_WAIT_S (60) s to free a core
  w=$((w + 2)); [ $w -ge "${CORE_WAIT_S:-60}" ] && { echo "no free core in ${CORE_WAIT_S:-60} s" >&2; exit 2; }; sleep 2; done
if [ -n "$vstep" ]; then   # value family (Orchestrator 2026-11-29): a monotone table with AND/OR size M in 9..12 goes to the Sol
  # engine (sol_fit.py --value, VALUE_SOL_S 3000: M = 12 takes 3-4 compiles of ~7 min (78405: 1456 s); k = M proved for every AND/OR/NOT circuit), anything else to value6_gen.py (exact k by CEGAR,
  # gate-elimination chain + LRAT leaf, k <= 8); sol_gen exits 3 at once when the table is not monotone, M <= 8 or M > 12
  if [ "$route" = value-rep ] || [ "$route" = value-rep-not ]; then   # one-a-side promise value (Harness4 2026-12-01, ~300 units): value_promise_gen.py, k by the circsat race
    # down from value_max, lower bound by Lomchat's engine (#133136, our value7 engine on the 25 promise rows); ~275 KB, 57 s / 4.0 GB at k = 8
    # rep_value_gen.py first (Harness2 / Harness4 2026-12-01): Kao's merged CircP engine (#133031), signed or AND/OR, any n x n; k = liverep's
    # exact AND/OR size (signed: circsat race), <= REP_VALUE_KMAX (10). Signed 5x5 k = 9: 104 KB / 3.98 GB (Lomchat's: 275 KB / 6.3 GB);
    # 6x6 AND/OR k = 10: ~110 KB / 5.6 GB. value_promise_gen.py (Lomchat's engine) only as the fallback, on rc 2 / 3
    # "at most one NOT" 6x6 family (route value-rep-not, koolkao's #135831 shape, Harness2 2026-12-02): rep_value_gen's notcount mode, the one-NOT witness
    # (k = signed minimum, <= 1 NOT gate) from master/leases/valuenot/<table>.json (Harness4's search) else its own signed search; the root split is fitted on
    # the box (~3 min, 4 runs at a time: master/repnot.1..4.lock); k = 11: ~114 KB, 5.0 GB, 1 min on the box. No fallback engine.
    wn=; [ "$route" = value-rep-not ] && [ -f "$PENP/master/leases/valuenot/$rtab.json" ] && wn=$PENP/master/leases/valuenot/$rtab.json
    [ "$route" = value-rep-not ] && { [ -n "${PNP_BOX:-}" ] || box_need repnot; }
    vo=$(timeout "${REP_VALUE_S:-600}" "$T/sat-venv/bin/python" -I "$T/rep_value_gen.py" "$lease" "$wt/.pnp/$id.value.lean" ${wn:+--circuit "$(cat "$wn")"}); rc=$?; rvg=1
    if { [ $rc = 2 ] || [ $rc = 3 ] || [ $rc = 124 ]; } && [ "$route" = value-rep ]; then rvg=   # 6x6 AND/OR above rep_value_gen's k: odinfree's engine (Harness4 2026-12-01,
      # sixval_gen.py on #134376's DP over sub-rectangles; k = 13 / 14 4.25 / 5.15 GB on the box): liverep per node, on the box through heavy()
      # AND/OR 6x6 only (a signed / NOT-count statement is not its shape: rc 3 at once, no box wait); box only, never a local run above the
      # 12G check cap (Orchestrator 2026-12-02: L-meta-125141 waited 360 s for the box, then 600 s for a local 40G capmem that cannot start)
      rc=3; case $rt in *basis=andor\ *) case $rn in 6x6|6) [ -n "${PNP_BOX:-}" ] || box_need sixval; rc=2
        [ -n "${PNP_BOX:-}" ] && { sxv=1; vo=$("$T/rrun.sh" -m 40G -t 45m -i "$lease" -o "$wt/.pnp/$id.value.lean" -- env SIXVAL_PAR="${SIXVAL_PAR:-24}" python3 -I "$T/sixval_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?; [ $rc = 76 ] && rc=2; };; esac;; esac
      # signed 5x5 at k = 11 (Harness2 2026-12-02): grayboywilliams' engine (merged V_meta_123603 etc., Apache-2.0), witness + bounds fit + root-split fit on the box
      # by grayboy_gen.py (~8 min, 289-294 KB, 5.3-5.4 GB on the box; Lomchat's engine below OOMs at k = 11); rc 3 = not k = 11: Lomchat's engine as before
      [ $rc = 3 ] && { sxv=; case $rn in 5x5|5) [ -n "${PNP_BOX:-}" ] || box_need grayboy;; esac; [ "${GRAYBOY:-1}" = 1 ] && { vo=$(timeout "${GRAYBOY_S:-1500}" "$T/sat-venv/bin/python" -I "$T/grayboy_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?; }
        [ $rc = 3 ] && { vo=$(timeout "${VALUE_PROMISE_S:-600}" "$T/sat-venv/bin/python" -I "$T/value_promise_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?; }; }
    fi
    [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
  else
  v7t=$(python3 -I -c 'import json,re,sys; m=re.match(r"The 7-input function with table (\d+) ", json.load(open(sys.argv[1]))["gap"].get("title", "")); print(m[1] if m else "")' "$lease")
  [ -z "$v7t" ] && [ "$route" = value ] && [ "$rn" = 7 ] && v7t=$rtab   # a renamed title: the table from the statement
  if [ -n "$v7t" ]; then   # seven inputs (owner's order 2026-11-30, ~2,500 units): value7_gen.py on PR 101717's live-set engine, monotone tables,
    # k = AND/OR size; the witness value7_cache.py kept for this table (master/leases/value7/<T>.json, whose file compiled on the box) first
    w7=$PENP/master/leases/value7/$v7t.json; [ -f "$w7" ] || w7=
    wc7=$PENP/master/leases/value7/$v7t.cole.json; [ -f "$wc7" ] || wc7=
    rc=3; [ -n "$wc7" ] && [ -z "$w7" ] || {   # only a cole witness kept: its engine directly (Harness2: never the engine whose file did not compile)
    vo=$(timeout "${VALUE7_S:-300}" ${core:+taskset -c $core} python3 -I "$T/value7_gen.py" "$lease" ${w7:+--witness "$w7"} "$wt/.pnp/$id.value.lean"); rc=$?; }
    if [ $rc = 3 ] && [ "${VALUE_COLE:-1}" = 1 ]; then   # not monotone (Harness4 2026-11-30): Cole's engine (cole_gen.py, NOT free, k = lst's least G,
      # exact by the rejection at k-1), the cache's rows first (master/leases/value7/<T>.cole.json, a file that compiled)
      vo=$(timeout "${VALUE7_S:-300}" ${core:+taskset -c $core} "$T/capmem" -m 4G "$T/sat-venv/bin/python" -I "$T/cole_gen.py" "$lease" ${wc7:+--witness "$wc7"} "$wt/.pnp/$id.value.lean"); rc=$?
    fi
    [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
  else
  rc=3; [ "${VALUE_SOL:-1}" = 1 ] && { so=$(timeout "${VALUE_SOL_S:-3000}" python3 -I "$T/sol_fit.py" "$lease" "$wt/.pnp/$id.value.lean" --value 2>&1); rc=$?
    echo "$so" | tail -4 >&2; vo=$(echo "$so" | grep -oE "^k=[0-9]+ module=[A-Za-z0-9_.]+" | tail -1); [ $rc = 0 ] && [ -z "$vo" ] && rc=1; }
  [ $rc = 124 ] && exit 2; [ $rc = 3 ] || [ $rc = 0 ] || exit 2   # Sol fit failed (k < M, or a bound the fit cannot lower): out_of_time
  [ $rc = 3 ] && [ "${VALUE6NM:-1}" = 1 ] && {   # not monotone, k 9..11 (Harness4 2026-12-02): value6nm_gen.py on the merged V_meta_76702 engine
    # (Sol engine + NOT bridge, ~80 merged siblings); P = 400 pairs by Hamming distance (Eklund's rule); ~255 KB, ~80 s / 3.5 GB; rc 3: k <= 8 or monotone
    vo=$(timeout "${VALUE6NM_S:-300}" ${core:+taskset -c $core} "$T/capmem" -m 2G "$T/sat-venv/bin/python" -I "$T/value6nm_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?
    [ $rc = 0 ] && evr=value6nm; case $vo in *" mig "*) vmig=1; evr=value6mig;; esac   # evr: the route name early submit (EARLY_SUBMIT / EARLY_SUBMIT_BOX) sees   # k = 13 copied from value6mig_cache.py (Miguel's engine, compiled on the box: ~450 KB, 3.8-4.0 GB)
    [ $rc = 0 ] || [ $rc = 3 ] || exit 2; }
  if [ $rc = 3 ]; then
  rc=2; [ "${VALUE_COLE:-1}" = 1 ] && {   # Cole's engine first (Harness4 2026-11-30: cole_gen.py, L_meta_70857 #75192: 128 point pairs, NOT
    # free, ~28 KB, 11-30 s / 3-4 GB; 13 of the 18 value6 k = 8 "nofit" tables, where value6_gen's LRAT leaf passes 3.2 MB); free-NOT size < k: exit 2 in seconds
    vo=$(timeout "${COLE_S:-180}" ${core:+taskset -c $core} "$T/capmem" -m 4G "$T/sat-venv/bin/python" -I "$T/cole_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?; }
  [ $rc = 0 ] || { vo=$(timeout "${VALUE_S:-300}" ${core:+taskset -c $core} "$T/capmem" -m 2G "$T/sat-venv/bin/python" -I "$T/value6_gen.py" "$lease" "$wt/.pnp/$id.value.lean"); rc=$?; }
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
  fi
  fi
  fi   # value-rep
  k=${vo#k=}; k=${k%% *}; echo "value generator: $vo" >&2
  vo=$(cd "$wt" && tools/pnp.sh value "$id" "$k" 2>&1) || { echo "pnp.sh value $id $k: $vo" >&2; exit 1; }
  case $vo in *"exists already"*) [ -z "$dry" ] && { echo "$id: its file for k = $k is already on main" >&2; exit 5; } ;; esac
  read -r file mod < <(python3 -I -c 'import json,sys; g=json.load(open(sys.argv[1]))["gap"]; print(g["file"], g["module"])' "$wt/.pnp/$id.json")
  cp "$wt/.pnp/$id.value.lean" "$wt/$file"
elif { [ "$route" = rep-no ] && case ${rex:-} in *ReadsBack*) true;; *) false;; esac; } || grep -qE '"title": "Side-(five|six) table [0-9]+: no AND/OR circuit' "$lease"; then   # Side "no" unit = the refute twin of the "an" unit id-1
  # (Master / Harness4 2026-11-29). autosolve.py on the positive statement (liverep exact, lsr): a circuit of <= k gates = the unit is
  # false, exit 4 (grab releases statement_seems_false; the "an" unit id-1 is proved from its own lease). None at k: a 5x5 unit is
  # proved true by side_refute.py (rep_lower_gen's ¬ RepSizeAtMost, ReadsBack dropped), checked below. 6x6 with no circuit: exit 2.
  pos=$wt/.pnp/$id.pos.json; mkdir -p "$wt/.pnp"
  python3 -I -c 'import json,re,sys; d=json.load(open(sys.argv[1])); g=d["gap"]; st=g["statement"].strip(); st=re.sub(r"^¬\s*\((.*)\)$", r"\1", st, flags=re.S); g["statement"]=st; json.dump(d, open(sys.argv[2], "w"))' "$lease" "$pos"
  heavy 2G "${SIDE_NO_S:-480}s" "$pos" "$wt/.pnp/$id.circuit.json" "$T/sat-venv/bin/python" -I "$T/autosolve.py" "$pos" "$wt/.pnp/$id.circuit.json"; rc=$?
  [ $rc = 3 ] && exit 3
  [ $rc = 0 ] && { echo "a circuit of <= k gates exists: the unit is false; its 'an' twin $(echo "$id" | awk -F- '{print $1"-"$2"-"$3-1}') holds" >&2; exit 4; }
  [ $rc = 8 ] || [ $rc = 2 ] || { echo "no circuit in the time (rc=$rc): no claim" >&2; exit 2; }
  case $rt in *basis=andornot*) echo "no AND/OR/NOT circuit found, and no generator for a signed lower bound: no claim" >&2; exit 2;; esac   # side_refute is AND/OR only
  python3 -I "$T/side_refute.py" "$lease" -o "$wt/$file" || { echo "no circuit by lsr, and no proof generator (6x6, or k > |R| + 1)" >&2; exit 2; }
elif [ "$route" = table2-7 ] || grep -q '"title": "Increasing seven-input function with table [0-9]*: each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger"' "$lease"; then
  # Table 2 on seven inputs (Harness4 2026-11-30, ~1,100 units): value7_gen's file for k = M (PR 101717's live-set engine: every
  # AND/OR/NOT circuit has >= M gates) + solveT2 and the unit's theorem (table2_7_gen.py, the shape of #117504); witness from
  # value7_wit / value7_cache (master/leases/value7/<T>.json) when kept, else lst (k <= 11). 114407 / 114511 (k = 11): 251 KB, 4.4-4.6 GB on the box
  t27t=$(python3 -I -c 'import json,re,sys; m=re.search(r"with table (\d+):", json.load(open(sys.argv[1]))["gap"].get("title", "")); print(m[1] if m else "")' "$lease")
  w7=$PENP/master/leases/value7/$t27t.json; [ -n "$t27t" ] && [ -f "$w7" ] || w7=
  mkdir -p "$wt/.pnp"; vo=$(timeout "${VALUE7_S:-300}" ${core:+taskset -c $core} "$T/sat-venv/bin/python" -I "$T/table2_7_gen.py" "$lease" "$wt/$file" ${w7:+--witness "$w7"}); rc=$?
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc; echo "table2_7_gen: $vo" >&2
  t27k=${vo#k=}; t27k=${t27k%% *}
elif [ "$route" = table2 ] || grep -q '"title": "Table 2: for the monotone six-input' "$lease"; then   # Sol engine, M = 5-13 (sol_fit.py); M = 14: dek_fit.py
  mkdir -p "$wt/.pnp"; timeout "${SOL_S:-900}" python3 -I "$T/sol_fit.py" "$lease" "$wt/$file" 2>&1 | tee "$wt/.pnp/$id.solfit.log"; rc=${PIPESTATUS[0]}
  # M >= 14 (sol_gen's live: none <= 13): Dekelsb's engine through dek_gen regen + one box compile (dek_fit.py, Harness4
  # 2026-11-30: 48533 / 47447 local 12G 10.2 / 11.7 GB); its local check waits politely (heavy_polite_acquire); T2_M14=0 to stop
  t2polite=
  if [ $rc = 3 ] && [ "${T2_M14:-1}" = 1 ] && grep -q "M >= 14" "$wt/.pnp/$id.solfit.log"; then
    timeout "${DEK_FIT_S:-3000}" python3 -I "$T/dek_fit.py" "$lease" "$wt/$file" 2>&1 | tee -a "$wt/.pnp/$id.solfit.log"; rc=${PIPESTATUS[0]}
    [ $rc = 3 ] && rc=2; t2polite=1
  fi
  t2m=$(grep -oP "^wrote .* M=\K\d+" "$wt/.pnp/$id.solfit.log" | tail -1)   # M >= 12: big local check (below)
  [ $rc = 124 ] && exit 2; [ $rc = 3 ] && exit 3; [ $rc = 0 ] || exit 2
  [ -n "$dry" ] && [ -z "$t2polite" ] && { git -C "$wt" checkout -q -f --detach upstream/main; git -C "$wt" clean -fdq lean/PEqualNP/Outside
    echo "$id: compiles (sol_fit, dry run, not submitted)"; exit 0; }   # sol_fit already compiled this exact file
elif [ "$route" = upper ] && [ "$rtab" != formula ] && grep -q 'Helpers.ReplayCol' "$lease"; then
  # Harness2 2026-12-03 (Orchestrator's runbook, family-alerts 23:30: "Six-input truth table N has an AND/OR/NOT circuit with at most k gates", ~120 units, ~30 pts):
  # table_upper_gen.py = the desk's sketch circuit (else lst) replayed by columns in Python, written as the merged ReplayCol shape (L_meta_131030): ~0.6 KB
  tu=$(timeout "${TABLE_UPPER_S:-90}" ${core:+taskset -c $core} python3 -I "$T/table_upper_gen.py" "$lease" "$wt/$file"); rc=$?; echo "$tu"
  case $tu in *NATIVE-OK*) native=1;; esac   # the colReplay re-check (EARLY_SUBMIT route `upper`)
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
elif [ "$route" = hull ] || [ "$route" = hull-no ] || grep -qE '"title": "Relation [0-9]+ on [0-9]+ classes(: the 0/1 points of its hull modulo [0-9]+ are (not )?exactly the relation| (equals|differs from) the set of 0/1 points of its hull modulo [0-9]+)' "$lease"; then
  # Harness2 2026-12-01 (L-lib family posted 12:20, ~400 units, prove + refute): hull_gen.py, the ZMod k span of (1, p), p in R, by
  # BFS: a witness point (refute) or one separating functional per point outside R (prove); 5-9 KB, check 4-20 s / <= 4.6 GB.
  # Exit 4 = the unit is false (its twin holds)
  hv=$(timeout "${HULL_S:-120}" ${core:+taskset -c $core} python3 -I "$T/hull_gen.py" "$lease" "$wt/$file"); rc=$?; echo "$hv"
  case $hv in *NATIVE-OK*) native=1;; esac   # every kernel fact re-checked in Python (EARLY_SUBMIT)
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
elif [ "$route" = twonot ] || grep -qE '"title": "Six-input table [0-9]+ requires at least two NOT gates"' "$lease"; then
  # Harness4 2026-12-03 (Orchestrator's runbook, family-alerts 23:40, ~100 units, ~31 pts): twonot_gen.py, a chain a <= b <= c <= d with
  # f = 1, 0, 1, 0 (Markov: two falls need two NOTs) + MarkedInversionRank.circuit_rank on the PermInputs.relabel of C; ~4 KB, check 19 s /
  # 6.6 GB (import Mathlib, as side-prog); exit 4 = no such chain (one NOT suffices: the unit is false)
  tn=$(timeout "${TWONOT_S:-60}" python3 -I "$T/twonot_gen.py" "$lease" "$wt/$file"); rc=$?; echo "$tn"
  case $tn in *NATIVE-OK*) native=1;; esac   # the chain re-checked in Python (EARLY_SUBMIT route `twonot`)
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
elif [ "$route" = notsave ] || grep -qE '"title": "At most (one|two) NOT gates? saves? nothing on the (four|five)-input monotone function with truth table' "$lease"; then
  # Harness4 2026-12-01 (reserved families, 13 + 92 units): notsave_gen.py, four inputs on grayboywilliams's open #124078
  # (kernel search, M 1..3, ~13 KB, 5 s), five inputs on Zigler's merged L_meta_79734 (sol13 engine on the lifted table, M 6..10,
  # ~250 KB, 75-141 s / 3.5-4.6 GB local compile: a mid check); 3 = M outside those ranges (released, no lane)
  [ -n "${core:-}" ] || core=$("$T/slots" 1 2>/dev/null) || core=   # box up: line 63 may leave it empty (Harness2)
  timeout "${NOTSAVE_S:-300}" ${core:+taskset -c $core} python3 -I "$T/notsave_gen.py" "$lease" "$wt/$file"; rc=$?
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
elif [ "${ONENOT_SOL:-1}" = 1 ] && { [ "$route" = onenot ] || grep -qE '"title": "(At fan-in two, one NOT gate saves nothing on edges|It is false that: Can one NOT gate shorten edge detection)' "$lease"; }; then   # ON by default (ONENOT_SOL=0 to stop); M = 15: baseFloor pre-check first, exit 3 when it does not fit 8G (33565)
  # one run at a time (onenot.lock; 7 parallel runs x liveg 2.2 GB left 4.6 GB free at 12:35 on 2026-11-28), inside capmem so its
  # liveg / lsg land in pnpfleet.slice; its Lean compile is a separate capmem 8G scope under heavy.lock
  # triage outside the lock (lsg, one core, ~1 min): only a unit at M = 15 queues for the lock (up to ONENOT_WAIT_S)
  # M <= 13 (no Sol template): CoreSearch generator (exact liveg) on cadavid1/max-otc's merged M = 13 form (L_meta_28120); ~48 KB, 50 s / 3.8 GB to check
  # cs8 only with liveg's witness (--gates: no second search), at most 2 at once (cs8.1/2.lock), ONENOT_CS_S (300 s) each
  # (Orchestrator 2026-11-28: six cs8 runs repeated liveg at 2.2 GB each for 11-13 min, 13 GB of RAM)
  cs8() { [ -n "$gates" ] || exit 3; tpl="$wt/.pnp/cs_tpl.lean"; git -C "$wt" show upstream/main:lean/PEqualNP/Outside/L_meta_28120.lean > "$tpl" || exit 3
    exec 6>"$PENP/master/cs8.1.lock"; flock -n 6 || { exec 6>"$PENP/master/cs8.2.lock"; flock -w "${BOX_LOCK_WAIT_S:-120}" 6 || exit 6; }
    heavy 2G "${ONENOT_CS_S:-300}s" "$tpl,$lease" "$wt/$file" python3 -I "$T/onenot_cs8_gen.py" "$tpl" "$lease" "$wt/$file" --gates "$gates" || { echo "onenot_cs8_gen rc=$?" >&2; exit 3; }; exec 6>&-; }
  # fast gate first (Orchestrator 2026-11-29): lsg 15 (90 s). In 40 one-NOT logs of 2026-11-28/29 every PR had "lsg 15 True" and
  # liveg <= 14 never concluded; "15 False" units (M >= 16 likely) went 0 for ~35. grab.sh releases one-NOT rc 2/3 out_of_time, no lane.
  tri=$(heavy 1G 5m "$lease" "" python3 -I "$T/onenot_sol_gen.py" "$lease" /dev/null --triage 2>&1); trc=$?; echo "$tri" >&2
  # M = 16 (Orchestrator 2026-11-29, box only, ONENOT16_FIT=0 to stop): "lsg 15 False" goes to 53126's engine at M = 16 (onenot16_gen:
  # lsg 16 witness, liveg bounds on the box, up to 3 fit rounds, full file on the box capped at 15 min; 52440 ~25 min in all, full compile 7 min / 7.2 GB;
  # a hard root like 51890 runs > 40 min: exit 2, out_of_time). No 16-gate witness: M >= 17, out of reach.
  m16=; case $tri in *"lsg 15 False"*)
    [ -s "$PENP/master/leases/box" ] && [ -z "${PNP_BOX:-}" ] && [ -z "${LOCAL_ONLY:-}" ] && "$T/rrun.sh" -- true && export PNP_BOX=$(cat "$PENP/master/leases/box")
    [ -n "${PNP_BOX:-}" ] || [ "${ONENOT16_FIT:-1}" != 1 ] || box_need onenot16   # box off: ask for it (box.need), wait <= 6 min
    [ -n "${PNP_BOX:-}" ] && [ "${ONENOT16_FIT:-1}" = 1 ] || { echo "onenot gate: M >= 16 (no 15-gate AND/OR circuit by lsg in 90 s), box down or ONENOT16_FIT=0: out of reach" >&2; exit 2; }
    # at most ONENOT16_PAR (2) units in this path (Orchestrator 2026-11-29: 20 auto slots sat waiting on one fit lock); none free:
    # exit 2 at once ("m16 busy", grab releases out_of_time). Each fit at FIT_PAR=3 (2 jobs x 3 x 9 GB) so two fit in the 115G slice
    lk=; for i in $(seq 1 "${ONENOT16_PAR:-2}"); do exec 5>"$PENP/master/onenot16.$i.lock"; flock -n 5 && { lk=$i; break; }; done
    [ -n "$lk" ] || { echo "m16 busy: ${ONENOT16_PAR:-2} M = 16 runs already in progress" >&2; exit 2; }
    timeout "${ONENOT16_FIT_S:-3600}" env ONENOT_M=16 FIT_PAR=${ONENOT16_FIT_PAR:-3} FIT_ROUNDS=${ONENOT16_ROUNDS:-3} FIT_FULL_T=${ONENOT16_FULL_T:-15m} python3 -I "$T/onenot16_gen.py" "$lease" "$wt/$file" --fit; rc=$?
    echo "onenot16_gen M=16 fit rc=$rc (2: no 16-gate witness = M >= 17, fit not settled, or full compile over 15 min)" >&2
    [ $rc = 0 ] || exit 2; m16=1;; esac
  if [ -z "$m16" ]; then
  # exact liveg up to 14 first (~120 s, 4G): a 13 or less goes straight to CoreSearch; inconclusive / 14 / none falls through to lsg triage
  es=$(python3 -I -c 'import json,re,sys; L=re.search(r"\(\[([\d, ]+)\] : List ℕ\)", json.load(open(sys.argv[1]))["gap"]["statement"]).group(1).split(","); print(",".join("%s-%s" % (L[i].strip(), L[i+1].strip()) for i in range(0, len(L), 2)))' "$lease" 2>/dev/null)
  lgo="$wt/.pnp/liveg.out"; : > "$lgo"; [ -n "$es" ] && heavy 4G "${ONENOT_LIVEG_S:-120}s" "" "" "$T/liveg" 8 "$es" 0 0 0 14 26 > "$lgo" 2>/dev/null
  lm=$(sed -n 's/.*N=\([0-9]*\) FOUND.*/\1/p' "$lgo" | head -1)
  gates=$([ -n "$lm" ] && python3 -I -c 'import json,re,sys; o=open(sys.argv[1]).read().split("FOUND",1)[1]; print(json.dumps([[op,[int(a),int(b)]] for op,a,b in re.findall(r"w\d+ = (and|or) \[(\d+), (\d+)\]", o)]))' "$lgo")
  echo "onenot liveg <= 14: ${lm:-inconclusive}" >&2
  if [ -n "$lm" ] && [ "$lm" -le 13 ]; then cs8
  elif [ $trc != 0 ]; then cs8
  else
  [ -s "$PENP/master/leases/box" ] && [ -z "${PNP_BOX:-}" ] && [ -z "${LOCAL_ONLY:-}" ] && "$T/rrun.sh" -- true && export PNP_BOX=$(cat "$PENP/master/leases/box")   # box down: local limits (1 check, <= 5 s)   # M = 15 compiles on the remote box (gitignored address; first proof 34228, PR #59441)
  [ -n "${PNP_BOX:-}" ] || case $tri in *"lsg 15 True, 14 False"*) box_need onenot15;; esac   # M = 15: no local compile fits 8G (SOL_NO_LOCAL15), the box fit is the route
  ot=3000 ct=30m om=5G; [ -n "${PNP_BOX:-}" ] && ot=6000 ct=100m om=1G   # remote fit + full compile took 52 min on 34228
  nl=1; [ -n "${PNP_BOX:-}" ] && nl=${ONENOT_PAR:-6}   # compiles on the box: 6 one-NOT runs at once (onenot.1-6.lock; 3 on the 16-core box), else 1
  lk=; for i in $(seq 1 "$nl"); do exec 5>"$PENP/master/onenot.$i.lock"; flock -n 5 && { lk=$i; break; }; done
  [ -n "$lk" ] || { exec 5>"$PENP/master/onenot.1.lock"; flock -w "${ONENOT_WAIT_S:-120}" 5 || { echo "every one-NOT slot busy" >&2; exit 6; }; }   # <= 2 min on a box lock (Orchestrator 2026-11-29)
  timeout "${ONENOT_S:-$ot}" env SOL_NO_LOCAL15=1 CAPMEM_RESERVE_G=${SOL_RESERVE_G:-2} "$T/capmem" -m $om -t $ct python3 -I "$T/onenot_sol_gen.py" "$lease" "$wt/$file"; rc=$?
  echo "onenot_sol_gen rc=$rc (75 onenot.lock wait or capmem no room, 124 timeout, 3 other M / floor over 8G, 2 not proved or killed)" >&2
  [ $rc = 75 ] && { echo "another one-NOT run holds onenot.lock" >&2; exit 6; }   # busy: grab.sh releases an auto slot at once (no handoff)
  # M = 15 that the 36030 shape cannot fit (baseFloor over 8G): 53126's engine at ONENOT_M=15 with the box fit (Harness2 2026-11-29:
  # 33565 compiled 478 KB, 10.7 GB, 7 min on the box, vertex 4 cubed); box only, ONENOT15_FIT=0 to stop
  if [ $rc = 3 ] && [ -n "${PNP_BOX:-}" ] && [ "${ONENOT15_FIT:-1}" = 1 ] && case $tri in *"lsg 15 True, 14 False"*) true;; *) false;; esac; then
    timeout "${ONENOT15_FIT_S:-6000}" env ONENOT_M=15 python3 -I "$T/onenot16_gen.py" "$lease" "$wt/$file" --fit; rc=$?
    echo "onenot16_gen M=15 fit rc=$rc" >&2; [ $rc = 0 ] || exit 2; fi
  [ $rc = 124 ] && exit 2; [ $rc = 3 ] && cs8; [ $rc = 0 ] || [ $rc = 3 ] || exit 2   # 3 with a liveg witness <= 14: try CoreSearch; none: cs8 exits 3
  fi
  fi   # m16
elif grep -qE '"title": "Side-five table [0-9]+: no program of at most [0-9]+ union and intersection gates over free one-sided sets' "$lease"; then
  # Harness4 2026-11-29: merged L_meta_61339 (k = 6 only, data-only: mask + 4-row / 4-column antichain); 3 = k != 6, 2 = no antichain (no claim)
  timeout 120 python3 -I "$T/side_prog_gen.py" "$lease" "$wt/$file"; rc=$?
  [ $rc = 0 ] || exit $rc
elif grep -qE '"title": "(On five input bits, three|Three) ordered outputs' "$lease"; then   # Normal5's template (L-meta-49912): exit 4 = unit false
  timeout "${THREE_S:-600}" taskset -c "$core" python3 -I "$T/three_out_gen.py" "$lease" "$wt/$file"; rc=$?
  [ $rc = 3 ] && { timeout "${THREE_S:-600}" taskset -c "$core" python3 -I "$T/three_out_fit_gen.py" "$lease" "$wt/$file"; rc=$?; }   # true "fit" unit (foudres L-meta-50062)
  [ $rc = 124 ] && exit 2; [ $rc = 0 ] || exit $rc
else
# signed two-lit at k >= 14: circsat needs ~4 min (L-meta-58881, 59070 found by lanes at 15), 600 s by default
as_s=120; grep -qE '(FanInTwo|Monotone2) C ∧ C\.size ≤ [0-9]+ ∧ ∀ i j' "$lease" && as_s=600; grep -q 'NestedCover.ReadsBack' "$lease" && as_s=600   # side-table: lsr 120 s + liverep 300 s on 6x6   # every two-lit form (Orchestrator 2026-11-29: 59/70 hit the 120 s cap, leaders take ~7 min)
echo "autosolve.py limit ${AUTOSOLVE_S:-$as_s}s" >&2
grep -q "FanInTwo C ∧ C\.size ≤ [0-9]* ∧ ∀ i j" "$lease" && c2=$("$T/slots" 2 2>/dev/null) && core=$c2   # box off: the race runs natural + reversed, one core each (box: 8 orders there, 0.2 GB peak for all 8)
CAPMEM_WAIT_S=${CAPMEM_WAIT_S:-20} heavy ${AUTOSOLVE_MEM:-2G} "${AUTOSOLVE_S:-$as_s}s" "$lease" "$wt/.pnp/$id.circuit.json" "$T/sat-venv/bin/python" -I "$T/autosolve.py" "$lease" "$wt/.pnp/$id.circuit.json"
rc=$?; [ $rc = 3 ] && exit 3; [ $rc = 2 ] && exit 4; [ $rc = 8 ] && exit 8; [ $rc = 0 ] || exit 2   # 8: none by one method (liverep / livetl)
python3 -I "$T/circuit2lean.py" "$lease" "$wt/.pnp/$id.circuit.json" -o "$wt/$file" || exit 1
fi
core=$("$T/slots" 1) || core=   # the check runs on a free core if there is one
pin() { if [ -n "$core" ]; then taskset -c "$core" "$@"; else "$@"; fi; }
# a Sol-sized file (> 100 KB, ~4-6 GB to check) takes master/heavy.lock like the generators' compiles, so two never overlap
# (Claude Desktop OOM-killed at 11:37 on 2026-11-28 with several unlocked 6G checks running)
chk_m=6G; [ "$(stat -c %s "$wt/$file" 2>/dev/null || echo 0)" -gt 307200 ] && chk_m=8G   # M = 15 one-NOT files (~350 KB) peak at 6.74 GB
[ "$(stat -c %s "$wt/$file" 2>/dev/null || echo 0)" -gt 430080 ] && chk_m=12G   # 53126-engine M = 15 files (33565: 478 KB, 10.7 GB on the box), under heavy.lock alone
# a file onenot16_gen --fit compiled on the box: cap = its box peak + ~2 GB (8-12G; 52440 M = 16: 7.3 GB -> 9G), and the check waits up to
# CHECK_WAIT_S (1800 s) for that memory: 25 min of box work is not thrown away on a busy desktop (52440 --dry: 12G + 4G never free in 600 s)
bp=$(grep -oP "Maximum resident set size \(kbytes\): \K\d+" "$wt/$file.fit/full.lean.rlog" 2>/dev/null)
if [ -n "$bp" ]; then g=$(( bp / 1048576 + 3 )); [ $g -lt 8 ] && g=8; [ $g -gt 12 ] && g=12; chk_m=${g}G; export CAPMEM_WAIT_S=${CHECK_WAIT_S:-1800}
  echo "local check: capmem $chk_m (box peak $(( bp / 1024 )) MB), waits up to ${CAPMEM_WAIT_S}s for memory" >&2; fi
# local check locks (heavy_lock.sh; Orchestrator 2026-11-29, wave #3): 100-300 KB (Table 2 / value M <= 11, 3.6-4.5 GB) take one
# of heavy.c1..c3 (c2, c3 only with memory and pnpfleet.slice room for 6 GB more) and heavy.lock shared; > 300 KB, value M = 12
# and Table 2 M >= 12 (~10 GB, Harness4: 84713's diag file 10.2 GB on the box) take heavy.gate + heavy.lock exclusive: alone
# EARLY_SUBMIT=<routes, comma-separated, or all> (owner 2026-12-01 ~19:15 UTC, CLAUDE.md Conventions; Orchestrator's order): for a route whose generator
# printed NATIVE-OK (every `decide +kernel` fact re-checked natively), open the PR before the local compile, keep the lease, compile in parallel:
# pass -> release submitted; fail -> close the PR, release out_of_time, verdict, EARLY-FAIL (early_submit.sh). Default off; never for a dry run or
# an unleased unit; a route without a native port never sets `native`.
epr=
# early-submit trigger (b) (the owner, 2026-12-01, CLAUDE.md ff4b3b9): the final file compiled on the box, byte for byte after tidy
# (box_ok.sh), counts as the check. Any route in EARLY_SUBMIT without a native re-check, and only where a box compile beats the local check
# (EARLY_SUBMIT_BOX, default value-rep,table2,value6mig (value6nm: its local check is ~60-90 s, a box compile is not faster); Table 2 at M >= 12 only: M <= 11 checks locally in ~1 min; value7 off: ~40 s local, Harness2)
if [ -z "${native:-}" ] && { [ -z "$dry" ] || [ "${EARLY_DRY:-}" = 1 ]; } && [ "${UNLEASED:-0}" != 1 ] && case ",${EARLY_SUBMIT:-}," in *",${evr:-${route%-no}},"*|*",all,"*) true;; *) false;; esac \
   && case ",${EARLY_SUBMIT_BOX:-value-rep,table2,value6mig}," in *",${evr:-${route%-no}},"*) true;; *) false;; esac \
   && { [ "${route%-no}" != table2 ] || [ "${t2m:-0}" -ge 12 ] 2>/dev/null; }; then
  b1=$SECONDS; bo=$(bash "$T/box_ok.sh" "$wt" "$id"); echo "${bo:-box_ok: no BOX-OK (normal path)} (${SECONDS}s since start, box_ok $((SECONDS-b1)) s${dry:+, EARLY_DRY: nothing sent})" >&2; case $bo in BOX-OK*) native=1;; esac
fi
if [ -n "${native:-}" ] && [ -z "$dry" ] && [ "${UNLEASED:-0}" != 1 ] && case ",${EARLY_SUBMIT:-}," in *",${evr:-${route%-no}},"*|*",all,"*) true;; *) false;; esac; then
  eo=$(bash "$T/early_submit.sh" --send "$wt" "$id" "$lease"); erc=$?; echo "$eo" >&2
  [ $erc = 3 ] && exit 2   # lease withdrawn: nothing sent
  [ $erc = 0 ] && { epr=${eo##*PR }; echo "$(date -u +%H:%M:%S) EARLY-SENT ${slot:-?} $id PR #$epr route=${evr:-${route%-no}}" >> "$PENP/master/leases/events.log"; }   # with EARLY-FAIL: the per-route rate by evlog.sh
fi
sz=$(stat -c %s "$wt/$file" 2>/dev/null || echo 0)
case $file in *V_*__k1[2-9].lean) sz=400000; chk_m=12G;; esac   # value Sol M = 12 (~274 KB) peaks at ~11 GB: 12G, alone
case $file in *V_*__k11.lean) chk_m=7G; export HEAVY_MID_G=7;; esac
[ -n "${rvg:-}" ] && case $file in *V_*__k10.lean) chk_m=8G; export HEAVY_MID_G=8;; esac   # rep_value_gen 6x6 k = 10: 5.6 GB on the box   # value7 k = 11 peaks at 3.8-5.4 GB on the box (value7_k.tsv): 7G cap, counted as 7 GB in heavy_room
case ${t27k:-} in 11) chk_m=7G; export HEAVY_MID_G=7;; 1[2-9]) sz=400000; chk_m=12G;; esac   # Table 2 on 7 inputs: the value7 file plus a few lines, charged the same
[ "${t2m:-0}" -ge 12 ] 2>/dev/null && { sz=400000; chk_m=12G; }
[ -n "${vmig:-}" ] && { sz=200000; chk_m=7G; export HEAVY_MID_G=7; case $file in *V_*__k1[01].lean) chk_m=8G; export HEAVY_MID_G=8;; esac; }   # kept Sol k = 11 (value6nm_gen pre-built): 6.74 GB on the box   # value6mig (Harness4 2026-12-02): 449 KB file, 3.85 GB local (287 s): a mid check at 7G
[ -n "${sxv:-}" ] && case $file in *V_*__k1[1-4].lean) sz=$(stat -c %s "$wt/$file" 2>/dev/null || echo 0); chk_m=8G; export HEAVY_MID_G=8;; esac   # sixval_gen k = 13 / 14: ~290 KB, 4.25 / 5.15 GB on the box: a mid check at 8G (Harness2)
. "$T/heavy_lock.sh"; hk=; [ "$sz" -gt 102400 ] && hk=mid; [ "$sz" -gt 307200 ] && hk=big; [ -n "${t2polite:-}" ] && hk=polite   # Table 2 M = 14: after the mid queue
[ -n "$hk" ] && "heavy_${hk}_acquire"
if [ -n "$dry" ]; then
  b0=$SECONDS; (cd "$wt/lean" && pin "$T/capmem" -m "$chk_m" lake build "$mod"); rc=$?; heavy_release
  # DRY_KEEP=<file> (reserve.py --prebuild, 2026-12-01): keep the file that built, and say its size and build time
  [ $rc = 0 ] && [ -n "${DRY_KEEP:-}" ] && cp "$wt/$file" "$DRY_KEEP" && echo "dry-keep: $(stat -c %s "$wt/$file") bytes, built in $(( SECONDS - b0 )) s -> $DRY_KEEP"
  git -C "$wt" checkout -q -f --detach upstream/main; git -C "$wt" clean -fdq lean/PEqualNP/Outside
  [ $rc = 0 ] && echo "$id: compiles (dry run, not submitted)"; exit $(( rc ? 1 : 0 ))
fi
echo "PHASE generated+locks ${SECONDS}s"
if ! (cd "$wt" && pin "$T/capmem" -m "$chk_m" tools/pnp.sh check "$id"); then
  heavy_release
  [ -n "$epr" ] && { bash "$T/early_submit.sh" --fail "$id" "$lease" "$epr" "${slot:-?}" "${evr:-${route%-no}}" >&2; git -C "$wt" checkout -q -f --detach upstream/main; exit 9; }
  exit 1
fi; heavy_release
if [ -n "$epr" ]; then   # the PR is open since before the compile: the compile passed, release submitted
  bash "$T/early_submit.sh" --done "$id" "$lease" "$epr" >&2; echo "submitted: PR #$epr open (https://github.com/open-goat/pequalnp-proofs/pull/$epr), early" >&2
  git -C "$wt" checkout -q -f --detach upstream/main; exit 0
fi
echo "PHASE checked ${SECONDS}s"
sleep $(( RANDOM % 2 ))   # was % 8 (avg 3.5 s on the race-critical path; Harness2 2026-12-03): the 429 it spread was on the release call, which retries 5/15/45 s after the PR
# a push GitHub rejects transiently ("! [remote rejected] ... (failed)", 70944 / 70948 at 14:14, no branch left on the fork) gets
# up to 2 more tries, 20 and 60 s apart; pnp.sh submit reruns cleanly (checkout -b || checkout, commit only if needed); its
# output, git push's stderr included, goes to this log
# gh pr create's GitHub 5xx ("HTTP 504: 504 Gateway Timeout (https://api.github.com/graphql)": 107399 lost on 2026-11-30 09:50,
# branch pushed, no PR, released other, never re-leasable) retries too: a PR GitHub made despite the 5xx is found below
sub_extra=
if [ "${UNLEASED:-0}" = 1 ]; then   # the invitation must still hold now: open, reserved, a finished proof invited, no PR, no earmark
  python3 -I "$T/unleased.py" --confirm "$id" >&2 || { git -C "$wt" checkout -q -f --detach upstream/main; echo "$id: invitation gone at submit time: not sent" >&2; exit 2; }
  sub_extra=--unleased
fi
sub_ok=; for w in 0 10 30 60; do sleep $w; out=$(cd "$wt" && tools/pnp.sh submit "$id" $sub_extra 2>&1); r=$?; echo "$out" >&2
  [ $r = 0 ] && { sub_ok=1; break; }
  case $out in *"remote rejected"*|*"impossible de pousser"*|*"failed to push"*|*"Could not resolve host"*|*"returned error: 5"*|*"HTTP 5"[0-9][0-9]*|*"Gateway Time"*|*"Bad Gateway"*|*"Service Unavailable"*) echo "submit: push or PR creation failed transiently (try after ${w}s), retrying" >&2;; *) break;; esac; done
if [ -z "$sub_ok" ]; then
  # once the PR is open the unit is submitted: only pnp.sh's last desk call (release reason=submitted) may have failed (429).
  # Redo it with backoff and exit 0; never rc 1 with an open PR (grab released 8 such units `other`, 2026-11-29)
  # the PR URL pnp.sh printed first: gh's search index lags a PR opened seconds before (107390 / 107426 / 107429 / 107395,
  # 2026-11-30: PR open, desk 429, search empty -> rc 1, linked by hand)
  pr=$(echo "$out" | grep -oP '^https://github\.com/open-goat/pequalnp-proofs/pull/\K[0-9]+' | tail -1)
  [ -n "$pr" ] || pr=$(gh pr list --repo open-goat/pequalnp-proofs --author TheoN70 --search "$id in:title" --state open --json number,title --jq ".[] | select(.title==\"$id\") | .number" 2>/dev/null | head -1)
  [ -n "$pr" ] || exit 1
  [ "${UNLEASED:-0}" = 1 ] && { echo "submitted unleased: PR #$pr open (https://github.com/open-goat/pequalnp-proofs/pull/$pr)" >&2; git -C "$wt" checkout -q -f --detach upstream/main; exit 0; }   # no lease to release
  lid=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$lease" 2>/dev/null)
  for w in 5 15 45 $((60 + RANDOM % 30)); do sleep $w; c=$(curl -sS -o /dev/null -w '%{http_code}' --max-time 20 -X POST "https://pequalnp.com/desk/release?lease=$lid&reason=submitted" 2>/dev/null)
    echo "post-PR desk call (PR #$pr): http $c" >&2; [[ "$c" == 2* ]] && break; done
  echo "submitted: PR #$pr open (https://github.com/open-goat/pequalnp-proofs/pull/$pr)" >&2
fi
git -C "$wt" checkout -q -f --detach upstream/main
