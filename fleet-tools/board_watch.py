#!/usr/bin/env python3
"""board_watch.py: offerable desk/board units of families autosolve covers, best points first (read-only, stdlib).

usage: curl -s https://pequalnp.com/desk/board | python3 -I board_watch.py [--soon] [--max N]
       python3 -I board_watch.py --demo
Prints `<id> <points> <family>` per unit: offerable, title in FAMILIES, no line in master/verdicts.txt, not in a
busy-* file. --soon also lists not-offerable ones whose frees_at is within 10 min (marked `soon`).
Master (owner OK 2026-11-28: desk/board at most once a minute): every 60 s curl | board_watch, then
`grab.sh --unit <id> auto<k>` onto free auto slots, at most 10 a minute.
Titles are the desk's (statements are not on the board); autosolve still checks the statement and exits 3 when its
shape is not covered. Table 2 (title carries the table): offered only when its AND/OR size M is in 5..14 (14: dek_fit.py on Dekelsb's engine, M from table2_m14.py's lst lines; sol_gen: 5-10 on 43480's
engine with regenerated roots, 11-12 David Li's templates, 13 sol13_gen), M measured once per table by `live` mode 0 (hi 13, 4 s
cap: no answer = big) into master/leases/table2_m.tsv (`<table> <M|big> <utc>`), at most TABLE2_MEASURE_S (30) s of new tables per run.
"""
import datetime, glob, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(__file__))
LEASES = os.path.join(HERE, "..", "master", "leases")
VERDICTS = os.path.join(HERE, "..", "master", "verdicts.txt")
CLONE = os.path.join(HERE, "..", "..", "pequalnp-proofs")   # the shared clone: git fetch / ls-tree only, no checkout touched

def merged_ids():   # ids whose file (L_meta_N.lean, V_meta_N__kK.lean, ...) is already on upstream/main (Orchestrator 2026-12-02, Scout: 3 of 4 value6 AUTO-FAILs were rc 5, merged and leased by name anyway).
    # Local ls-tree of upstream/main (~30 ms, no desk call); a background fetch at most every MERGED_FETCH_S (180) s, never blocking this run. BOARD_WATCH_GIT=0: off (demo).
    if os.environ.get("BOARD_WATCH_GIT") == "0": return set()
    st = os.path.join(LEASES, "board", "merged.fetch")
    try:
        if time.time() - os.path.getmtime(st) > int(os.environ.get("MERGED_FETCH_S", "180")): raise OSError
    except OSError:
        try:
            open(st, "a").close(); os.utime(st)
            subprocess.Popen(["timeout", "90", "flock", "-w", "60", os.path.join(HERE, "..", "..", "pequalnp-fetch.lock"), "sh", "-c", 'git -C "$0" fetch -q upstream main && touch "$1"', CLONE, os.path.join(HERE, "..", "master", "leases", "board", "upstream.fetch")], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        except OSError: pass
    try: out = subprocess.run(["git", "-C", CLONE, "ls-tree", "--name-only", "upstream/main", "lean/PEqualNP/Outside/"], capture_output=True, text=True, timeout=20).stdout
    except (OSError, subprocess.SubprocessError): return set()
    return {"L-%s-%s" % (m[1], m[2]) for m in re.finditer(r"/[LV]_([a-z]+)_(\d+)(?:__k\d+)?\.lean$", out, re.M)}
FAMILIES = [   # (family, title regex): autosolve.sh / autosolve.py routes, from the titles of our leases (2026-11-28)
    ("two-lit-not", r"^The two-lit function of the graph H on \d+ points.* AND/OR/NOT circuit"),   # signed: autosolve often times out
    ("two-lit", r"^The two-lit function of the graph H on \d+ points"),
    ("one-a-side", r"^One-a-side promise: the \d+ by \d+ bipartite graph with mask \d+ has a fan-in-two AND/OR circuit"),
    ("one-a-side", r"graph with mask \d+ is represented on the one-a-side promise by an AND/OR circuit"),
    ("rep-table", r"^Table \d+a, \d+ by \d+, mask \d+: represented by an AND/OR circuit"),
    ("onenot-pos", r"^At fan-in two, one NOT gate saves nothing on edges"),
    ("edge-upper", r"^An AND/OR(/NOT)? circuit of fan-in at most two with at most \d+ gates computes the edge function"),
    ("table2", r"^Table 2: for the monotone six-input f"),   # sol_gen / sol13_gen: M = 5-13, dek_fit M = 14 (table2_m.tsv), else never offered
    ("three-out", r"^(On five input bits, three|Three) ordered outputs"),
    ("table-upper", r"^Six-input truth table \d+ has an AND/OR/NOT circuit with at most \d+ gates"),   # table_upper_gen.py (2026-12-03): the lease's sketch circuit, ReplayCol shape; every unit true by construction (witness6-t27-upper)
    ("twonot", r"^Six-input table \d+ requires at least two NOT gates$"),   # twonot_gen.py (2026-12-03): offered only when a 1,0,1,0 chain exists (else false)
    ("side-prog", r"^Side-five table \d+: no program of at most 6 union and intersection gates"),   # side_prog_gen: k = 6 only
    ("side-table", r"^Side-(five|six) table \d+: an AND/OR circuit of at most \d+ gates"),   # 2026-11-29 wave: prove side
    ("side-table-no", r"^Side-(five|six) table \d+: no AND/OR circuit of at most \d+ gates"),
    # Side-five FanInTwo (AND/OR/NOT, Harness2 2026-12-01, autosolve's rep route with NOT): every k measured on the board (9-19, 79 tables) has an
    # AND/OR circuit within k (liverep / lsr, <= 111 s at k = 17); k = 8 left out: 61922 / 69942 have none, circsat with NOT UNSAT (5 min a lease)
    ("side-not", r"^Side-five table \d+: an AND/OR/NOT circuit of at most (?!8 gates)\d+ gates"),
    ("value7", r"^The 7-input function with table \d+ has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller"),   # only tables value7_cache.py compiled on the box ("ok")
    # "at most one NOT" 6x6 value (koolkao's #135831 shape, rep_value_gen notcount mode, Harness2 2026-12-02): offered only when a one-NOT witness
    # of <= NC_KMAX (11) gates is kept in master/leases/valuenot/<table>.json ({"gates": [[op, [a, b]]..], "output": n}; Harness4's search)
    ("value-rep-not", r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates with at most one NOT"),
    ("hull", r"^Relation \d+ on \d+ classes(: the 0/1 points of its hull modulo \d+ are (not )?exactly the relation| (equals|differs from) the set of 0/1 points of its hull modulo \d+$)"),   # hull_gen: both sides (2026-12-01)
    ("value-rep-andor", r"^(Five|Six)-by-(five|six) table \d+ on one active row and one active column needs exactly VALUE AND/OR gates"),   # rep_value_gen: liverep k <= REP_VALUE_KMAX only
    ("value-rep", r"^On one active row and one active column, table \d+ needs exactly VALUE AND/OR/NOT gates of fan-in at most two$"),   # value_promise_gen: value_max <= VALUE_REP_KMAX only
    ("notsave", r"^At most (one|two) NOT gates? saves? nothing on the (four|five)-input monotone function with truth table \d+"),   # notsave_gen: M in its range only
    ("table2-7", r"^Increasing seven-input function with table \d+: each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger"),   # table2_7_gen: a kept value7 witness (<= 11) or a compiled ok only
    ("value6", r"^The six-input function with table \d+ has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller"),   # kind value: only tables value6_cache.py measured "ok" (k <= 8, file fits)   # a circuit = false (exit 4, the "an" twin is leased); none at k on 5x5 = proved by side_refute
]

def family(title, shapes=None):   # shapes: title keys family_react.py saw covered (a sample autosolve proved and submitted)
    f = next((f for f, p in FAMILIES if re.search(p, title or "")), None)
    return f or ("shape" if shapes and title_key(title or "") in shapes else None)

def title_key(t):   # as template_find.title_key (family_react.py, family_watch.py): numbers and runs of numbers -> one N
    t = re.sub(r"^(It is false that: )?A step toward: ", r"\1", t)
    t = re.sub(r"\d+", "N", t)
    return re.sub(r"N(?:[-x×,/ ]+N)+", "N", t).strip()

def shape_ok():   # master/leases/shape_ok.tsv, last line per key wins: `ok` keys are offered as family "shape", `bad` ones not
    st = {}
    try:
        for l in open(os.path.join(LEASES, "shape_ok.tsv")):
            f = l.rstrip("\n").split("\t")
            if len(f) >= 3: st[f[0]] = f[2]
    except OSError: pass
    return {k for k, v in st.items() if v == "ok"}

def held():
    ids = set()
    for f in glob.glob(os.path.join(LEASES, "busy-*")):
        try: ids.add(open(f).read().strip())
        except OSError: pass
    try: ids |= {l.split()[0] for l in open(VERDICTS) if l.strip()}
    except OSError: pass
    try:   # already tried by us (Master 2026-11-28: 52642, 52312, 52200 released out_of_time, no verdict line)
        ids |= set(re.findall(r"^\S+ (?:RELEASED|AUTO-RELEASED|AUTO-FAIL|SKIPPED\S*) \S+ (L-[a-z]+-\d+)", open(os.path.join(LEASES, "events.log")).read(), re.M))
    except OSError: pass
    return ids

def epoch(x):   # frees_at: ISO "2026-11-28T19:50:38.102Z" (or a number)
    if isinstance(x, (int, float)): return x
    try: return datetime.datetime.strptime(x[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=datetime.timezone.utc).timestamp()
    except (TypeError, ValueError): return None

def value6_ok():   # tables whose file value6_gen.py writes (value6_cache.py, lease-free; Orchestrator 2026-11-29: 64 value units
    # leased in 17 min with no route, all released): any other value6 unit is never offered
    last = {}   # the last line of a table wins (value6_cache measures v1 lines again)
    try:
        for l in open(os.path.join(LEASES, "value6_k.tsv")):
            t = l.split()
            if len(t) >= 3: last[t[0]] = (t[1], t[2])
    except OSError: return set()
    try: mig = {f[:-5] for f in os.listdir(os.path.join(LEASES, "value6mig")) if f.endswith(".lean")}   # value6mig_cache.py: k = 13 file built and compiled on the box
    except OSError: mig = set()
    return mig | {t for t, (v, k) in last.items() if v in ("ok", "nm") or (v == "sol" and k.isdigit() and int(k) <= 12)}   # nm: value6nm_gen (not monotone, k 9..11)   # sol M = 12: roots in 8 parts, ~11 GB   # ok: value6_gen (k <= 8); sol: sol_gen --value (monotone, k = M <= 12)

def value6_seen():   # every table value6_k.tsv has any line for (measured: ok / nm / sol / big / err ...)
    try: return {l.split()[0] for l in open(os.path.join(LEASES, "value6_k.tsv")) if l.split()}
    except OSError: return set()

def value6_pre():   # tables with a kept pre-built value6 file (value6mig_cache.py): offered as family value6pre, which board_loop never cools (Orchestrator 2026-12-02: foudress's pre-built bursts)
    try: return {f[:-5] for f in os.listdir(os.path.join(LEASES, "value6mig")) if f.endswith(".lean")}
    except OSError: return set()

def value7_ok():   # value7_cache.py / value7_wit.py verdicts by table (last line wins): ok / fail / nomono / nocole / nowit / big / err
    last = {}
    try:
        for l in open(os.path.join(LEASES, "value7_k.tsv")):
            t = l.split()
            if len(t) >= 2: last[t[0]] = t[1]
    except OSError: pass
    return last

def mono7(T):   # monotone 7-input table (value7_gen's route)
    return all(not T >> r & 1 or T >> (r | 1 << i) & 1 for r in range(128) for i in range(7))

V7_WIT = os.path.join(LEASES, "value7")
def value7_wits():   # tables with a kept witness (value7_wit.py / value7_cache.py)
    try: return {f[:-5] for f in os.listdir(V7_WIT) if f.endswith(".json") and not f.endswith(".cole.json")}
    except OSError: return set()

def value7_offer(T, v7, vmax=None, wits=None):
    """Orchestrator 2026-11-30 08:22 (the compile gate lost the race: 34 of 42 ok tables gone before the pass ended):
    offer an `ok` table, and any monotone table the cache has not judged (or judged err); never fail / nomono / nocole /
    nowit. Returns the rank boost: ok first (+1000 on the points column, which board_loop only sorts by), else 0."""
    st = v7.get(str(T))
    if st == "ok": return 1000
    if st in (None, "err") and mono7(T):
        # Harness2 2026-11-30 10:52-11:52: 22 of 27 value7 AUTO-FAILs were value_max 19 tables leased before their witness,
        # k >= 12 at lease time: without a witness, only a value_max <= VALUE7_KMAX (11) table is offered (k <= value_max)
        if wits is not None and str(T) not in wits and (vmax is None or vmax > int(os.environ.get("VALUE7_KMAX", "11"))): return None
        return 0
    return None

def table2_7_offer(T, v7, wits):
    """Table 2 on seven inputs (Harness4 2026-11-30): value7_gen's engine, so the same verdicts apply, except gtmax (a value
    unit's value_max, not this family's: Harness2); offered only with a witness kept (value7_wit: <= VALUE7_KMAX) or an ok"""
    st = v7.get(str(T))
    if st == "ok": return 1000
    if st in (None, "err", "gtmax") and str(T) in wits and mono7(T): return 0
    return None

def box_up(max_age=180):
    """leases/box.up fresh (grab.sh probes the box once a minute), as dek_fit.py requires"""
    if os.path.exists(os.path.join(LEASES, "box.owner-hold")): return False   # the owner stopped the box (2026-12-02): no box-only route, whatever box.up says
    try: return time.time() - os.path.getmtime(os.path.join(LEASES, "box.up")) <= max_age
    except OSError: return False

T2_TSV = os.path.join(LEASES, "table2_m.tsv")
def t2_table(title):
    m = re.search(r"table (\d+) \* 2\^32 \+ (\d+)", title or "")
    return str(int(m.group(1)) * 2 ** 32 + int(m.group(2))) if m else None

def table2_ok(board, lo=None, hi=None):
    """tables of offerable Table 2 titles whose AND/OR size M is in lo..hi; new tables measured by live (cached)"""
    lo = lo or int(os.environ.get("TABLE2_SOL_MIN", "5")); last = {}
    hi = hi or int(os.environ.get("TABLE2_SOL_MAX", "14"))   # 14: dek_fit.py, only for tables table2_m14.py marked "14" (">= 15" kept out)
    if hi >= 14 and not box_up(): hi = 13   # dek_fit compiles on the box only: 49225 leased 18:36 with the box off, rc 2 in 2 min
    try:
        for l in open(T2_TSV):
            t = l.split()
            if len(t) >= 2: last[t[0]] = t[1]
    except OSError: pass
    gs = sorted((g for g in board.get("gaps") or [] if family(g.get("title")) == "table2"), key=lambda g: g.get("offerable") is not True)   # offerable first
    todo = [t for g in gs for t in [t2_table(g["title"])] if t and t not in last]
    t0 = time.time(); budget = float(os.environ.get("TABLE2_MEASURE_S", "30"))
    for t in dict.fromkeys(todo):
        if time.time() - t0 > budget: break
        try:
            o = subprocess.run(["nice", os.path.join(HERE, "live"), "%016x" % int(t), "0x3f", "0", "0", "0", "13", "26"],
                               capture_output=True, text=True, timeout=4).stdout
        except (subprocess.TimeoutExpired, OSError): o = ""
        m = re.search(r"N=(\d+) FOUND", o); last[t] = m.group(1) if m else "big"
        try:
            with open(T2_TSV, "a") as f: f.write("%s %s %s\n" % (t, last[t], time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        except OSError: pass
    return {t for t, v in last.items() if v.isdigit() and lo <= int(v) <= hi}

SN_TSV = os.path.join(LEASES, "side_not.tsv")
SN_MEASURE = r"""
import sys, time; sys.path.insert(0, sys.argv[1]); import autosolve as A
for a in sys.argv[2:]:
    T, k = map(int, a.split(":")); c = A.liverep(5, 5, T, k, 10)
    print(a, "timeout" if c is None else "none" if c is False else "ok", flush=True)
"""
SN_RACE = r"""
import os, sys, time; sys.path.insert(0, sys.argv[1]); import autosolve as A, circuit2lean as c2l
for a in sys.argv[3:]:
    T, k = map(int, a.split(":")); pts = c2l.one_a_side(5, 5, T)
    c = A.race_circsat(10, k, sum(1 << r for r, v in pts if v), [r for r, _ in pts], False, int(os.environ.get("SIDE_NOT_RACE_PAR", "4")),
                       float(os.environ.get("SIDE_NOT_RACE_S", "90")))
    v = "timeout" if c == "timeout" else "unsat" if c is None else "sat"
    with open(sys.argv[2], "a") as f: f.write("%s %s %s\n" % (a, v, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
"""
def side_not_race(keys):
    """Start, in the background, the circsat-with-NOT race on up to SIDE_NOT_RACE_N (3) 'none' tables (Orchestrator 2026-12-01:
    measure before leasing, never pass them blind); one measurer at a time (flock -n), results appended to side_not.tsv."""
    keys = keys[:int(os.environ.get("SIDE_NOT_RACE_N", "3"))]
    if not keys: return
    try:
        subprocess.Popen(["flock", "-n", SN_TSV + ".lock", os.path.join(HERE, "sat-venv", "bin", "python"), "-I", "-c", SN_RACE, HERE, SN_TSV]
                         + keys, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                         start_new_session=True)
    except OSError: pass

def side_not_ok(board, todo_max=None, race=True):
    """'T:k' keys of side-not titles we offer (Orchestrator 2026-12-01 12:xx: the 116xxx side-not batch leased 10, submitted 2:
    no AND/OR circuit within k, circsat with NOT ran its 600 s): liverep (exact AND/OR, <= 3 s) finds a circuit within k
    ('ok', cached in master/leases/side_not.tsv), or k <= SIDE_NOT_NOT_KMAX (7: circsat with NOT settles in seconds)."""
    last = {}
    try:
        for l in open(SN_TSV):
            t = l.split()
            if len(t) >= 2: last[t[0]] = t[1]
    except OSError: pass
    keys = []
    for g in sorted(board.get("gaps") or [], key=lambda g: g.get("offerable") is not True):
        if family(g.get("title")) != "side-not": continue
        m = re.search(r"table (\d+): an AND/OR/NOT circuit of at most (\d+) gates", g["title"])
        if m: keys.append("%s:%s" % (m[1], m[2]))
    todo = [x for x in dict.fromkeys(keys) if x not in last and int(x.split(":")[1]) > int(os.environ.get("SIDE_NOT_NOT_KMAX", "7"))]
    todo = todo[:todo_max or int(os.environ.get("SIDE_NOT_MEASURE_N", "8"))]
    if todo:
        try:
            o = subprocess.run([os.path.join(HERE, "sat-venv", "bin", "python"), "-I", "-c", SN_MEASURE, HERE] + todo,
                               capture_output=True, text=True, timeout=float(os.environ.get("SIDE_NOT_MEASURE_S", "60"))).stdout
        except (subprocess.TimeoutExpired, OSError) as e: o = getattr(e, "stdout", "") or ""
        if isinstance(o, bytes): o = o.decode()
        stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        for l in o.splitlines():
            t = l.split()
            if len(t) == 2 and t[1] in ("ok", "none"):   # a timeout is measured again next time
                last[t[0]] = t[1]
                try:
                    with open(SN_TSV, "a") as f: f.write("%s %s %s\n" % (t[0], t[1], stamp))
                except OSError: pass
    kmax = int(os.environ.get("SIDE_NOT_NOT_KMAX", "7"))
    # liverep 'none' (no AND/OR circuit within k): the circsat-with-NOT race decides, in the background; 'sat' = offered, 'unsat' /
    # 'timeout' = stays off (Orchestrator 2026-12-01: the 8 none tables of the 116xxx batch had no answer from any method in 180 s)
    if race: side_not_race([x for x in dict.fromkeys(keys) if last.get(x) == "none" and int(x.split(":")[1]) > kmax])
    return {x for x in keys if last.get(x) in ("ok", "sat") or int(x.split(":")[1]) <= kmax}

HULL_TSV = os.path.join(LEASES, "hull_truth.tsv")
def hull_true(board, budget=None):
    """ids of hull titles whose side holds (Harness2 2026-12-01): the title carries everything (N = the relation's bitmask over
    the 2^n points, n, k, "exactly" or "not exactly"), so the false twin is never leased. hull_gen.hull_is_rel per (N, n, k),
    cached in master/leases/hull_truth.tsv (`N n k exact|bigger`), at most HULL_MEASURE_S (20) s of new ones per run."""
    sys.path.insert(0, HERE); import hull_gen as H
    last = {}
    try:
        for l in open(HULL_TSV):
            t = l.split()
            if len(t) >= 4: last[(t[0], t[1], t[2])] = t[3]
    except OSError: pass
    t0, budget, out, new = time.time(), float(os.environ.get("HULL_MEASURE_S", "20")) if budget is None else budget, set(), []
    for g in sorted(board.get("gaps") or [], key=lambda g: g.get("offerable") is not True):
        if family(g.get("title")) != "hull": continue
        m = re.match(r"Relation (\d+) on (\d+) classes: the 0/1 points of its hull modulo (\d+) are (not )?exactly", g["title"])
        m2 = re.match(r"Relation (\d+) on (\d+) classes (equals|differs from) the set of 0/1 points of its hull modulo (\d+)$", g["title"])
        if m2: key, refute = (m2[1], m2[2], m2[4]), m2[3] == "differs from"   # second wording (2026-12-01 13:10)
        elif m: key, refute = (m[1], m[2], m[3]), bool(m[4])
        else: continue
        if key not in last:
            if time.time() - t0 > budget: continue
            n, N, k = int(key[1]), int(key[0]), int(key[2])
            last[key] = "exact" if H.hull_is_rel([c for c in range(2 ** n) if N >> c & 1], n, k) else "bigger"; new.append(key)
        if (last[key] == "exact") != refute: out.add(g["id"])
    if new:
        try:
            with open(HULL_TSV, "a") as f: f.write("".join("%s %s %s %s\n" % (k + (last[k],)) for k in new))
        except OSError: pass
    return out

RV_TSV = os.path.join(LEASES, "value_rep_k.tsv")
SV_TSV = os.path.join(LEASES, "sixval_k.tsv")   # sixval_cache.py (Harness4, box, RRUN_BG): `6:T k|none|timeout <utc>`, last line per table wins
RV_MEASURE = r"""
import sys; sys.path.insert(0, sys.argv[1]); import autosolve as A
for a in sys.argv[2:]:
    n, T, kmax = map(int, a.split(":")); c = A.liverep(n, n, T, kmax, 10)
    print(a, "timeout" if c is None else "big" if c is False else len(c["gates"]), flush=True)
"""
def value_rep_ok(board, todo_max=None):
    """ids of AND/OR one-a-side value titles (value-rep-andor) whose exact AND/OR size (liverep, 10 s) is <= REP_VALUE_KMAX (10):
    rep_value_gen's reach (6x6 k = 11 peaks at 13.1 GB). Cached per n:T in master/leases/value_rep_k.tsv (`n:T k|big`), at most
    VALUE_REP_MEASURE_N (8) new tables per run; a liverep timeout is measured again next time."""
    kmax = int(os.environ.get("REP_VALUE_KMAX", "10")); last = {}; boxy = box_up()   # sixval_gen (k = 11..14) needs the box: without it only k <= kmax is offered
    try:
        for l in open(RV_TSV):
            t = l.split()
            if len(t) >= 2: last[t[0]] = t[1]
    except OSError: pass
    keys, sure = {}, set()
    for g in sorted(board.get("gaps") or [], key=lambda g: g.get("offerable") is not True):
        if family(g.get("title")) != "value-rep-andor": continue
        m = re.match(r"(Five|Six)-by-\w+ table (\d+) ", g["title"])
        if m: keys[g["id"]] = "%d:%s" % (5 if m[1] == "Five" else 6, m[2])
        # 6x6 above rep_value_gen's reach: sixval_gen (odinfree's #134376 engine, Harness4) proves k = 11..14 (box 4.3-5.2 GB). The desk's value_max
        # bounds k from above, so value_max <= SIXVAL_KMAX (14) puts the unit in reach whatever its exact k
        if m and m[1] == "Six" and type(g.get("value_max")) is int and g["value_max"] <= (int(os.environ.get("SIXVAL_KMAX", "14")) if boxy else kmax): sure.add(g["id"])
    todo = [k for k in dict.fromkeys(keys.values()) if k not in last][:todo_max if todo_max is not None else int(os.environ.get("VALUE_REP_MEASURE_N", "8"))]
    if todo:
        try:
            o = subprocess.run([os.path.join(HERE, "sat-venv", "bin", "python"), "-I", "-c", RV_MEASURE, HERE] + ["%s:%d" % (k, kmax) for k in todo],
                               capture_output=True, text=True, timeout=float(os.environ.get("VALUE_REP_MEASURE_S", "100"))).stdout
        except (subprocess.TimeoutExpired, OSError) as e: o = getattr(e, "stdout", "") or ""
        if isinstance(o, bytes): o = o.decode()
        stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        for l in o.splitlines():
            t = l.split()
            if len(t) == 2 and t[1] != "timeout":
                key = t[0].rsplit(":", 1)[0]; last[key] = t[1]
                try:
                    with open(RV_TSV, "a") as f: f.write("%s %s %s\n" % (key, t[1], stamp))
                except OSError: pass
    sv = {}
    try:
        for l in open(SV_TSV):
            t = l.split()
            if len(t) >= 2: sv[t[0]] = t[1]
    except OSError: pass
    big = int(os.environ.get("SIXVAL_KMAX", "14")) if boxy else kmax   # a measured k <= 14 (liverep exact, or lsr's upper bound: sixval_gen settles k itself)
    return {i for i, k in keys.items() if i in sure or (last.get(k, "").isdigit() and int(last[k]) <= kmax) or (sv.get(k, "").isdigit() and int(sv[k]) <= big)}

NS_TSV = os.path.join(LEASES, "notsave_m.tsv")
def notsave_ok(board, budget=None):
    """notsave titles whose table notsave_gen covers (n = 4: M 1..3, n = 5: M 6..10); M measured once per table (cached)"""
    sys.path.insert(0, HERE); import notsave_gen as N
    last = {}
    try:
        for l in open(NS_TSV):
            t = l.split()
            if len(t) >= 3: last[(t[0], t[1])] = t[2]
    except OSError: pass
    t0 = time.time(); budget = budget or float(os.environ.get("TABLE2_MEASURE_S", "30"))
    for g in board.get("gaps") or []:
        m = N.TITLE.match(g.get("title") or "")
        if not m: continue
        k = ("5" if m[2] == "five" else "4", m[3])
        if k in last or time.time() - t0 > budget: continue
        try: M = N.witness(int(k[1]), int(k[0]))[0]
        except Exception: M = None
        last[k] = str(M) if M else "none"
        try:
            with open(NS_TSV, "a") as f: f.write("%s %s %s %s\n" % (k[0], k[1], last[k], time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        except OSError: pass
    rng = {"4": (1, int(os.environ.get("NOTSAVE4_MAX", "10"))), "5": (4, int(os.environ.get("NOTSAVE5_MAX", "10")))}   # 90d5acb: four inputs M >= 4 by the 4 -> 5 lift, five inputs M 4 / 5 with fewer roots
    return {k for k, v in last.items() if v.isdigit() and rng[k[0]][0] <= int(v) <= rng[k[0]][1]}

def pick(board, skip, soon=False, now=None, vok=None, t2ok=None, v7ok=None, wits7=None, shapes=None, nsok=None, reserved=False, snok=None, hok=None, rvok=None, pre=None, seen=None, merged=None):
    # reserved=True (unleased.py --list, owner 2026-12-01): only `reserved` units of covered families, same gates, tag '<family> reserved'
    now = now or time.time(); out = []; vok = value6_ok() if vok is None else vok; v7ok = value7_ok() if v7ok is None else v7ok
    v7w = None; merged = merged_ids() if merged is None else merged
    t2ok = table2_ok(board) if t2ok is None else t2ok; shapes = shape_ok() if shapes is None else shapes
    for g in board.get("gaps") or []:
        f = family(g.get("title"), shapes); gid = g.get("id", "")
        if not f or gid in skip or gid in merged or not re.fullmatch(r"L-[a-z]+-\d+", gid): continue
        if f == "value6":
            tb = re.search(r"table (\d+)", g["title"])[1]
            if tb not in vok:   # blind offer (Orchestrator 2026-12-02, Scout: 72 of 123 value6 ids had another PR before our first board line, median -91 s, because value6_cache had not measured them yet): a title the cache has
                # no line for and whose desk value_max is <= VALUE6_BLIND_KMAX (11: nm and Sol cover every k <= 11; k = 12 needs a pre-built file) is offered at once; autosolve measures k itself and releases an uncovered one in seconds
                if seen is None: seen = value6_seen()
                vm = g.get("value_max")
                if tb in seen or not (type(vm) is int and vm <= int(os.environ.get("VALUE6_BLIND_KMAX", "11"))): continue
        boost = 0
        if f == "value7":
            if v7w is None: v7w = value7_wits() if wits7 is None else wits7
            boost = value7_offer(int(re.search(r"table (\d+)", g["title"])[1]), v7ok, g.get("value_max") if type(g.get("value_max")) is int else None, v7w)
            if boost is None: continue
        if f == "table2-7":
            if v7w is None: v7w = value7_wits() if wits7 is None else wits7
            boost = table2_7_offer(int(re.search(r"table (\d+)", g["title"])[1]), v7ok, v7w)
            if boost is None: continue
        if f == "table2" and t2_table(g["title"]) not in t2ok: continue
        if f == "value-rep-andor":
            if rvok is None: rvok = value_rep_ok(board)
            if gid not in rvok: continue
        if f == "hull":
            if hok is None: hok = hull_true(board)
            if gid not in hok: continue
        if f == "side-not":
            if snok is None: snok = side_not_ok(board)
            m = re.search(r"table (\d+): an AND/OR/NOT circuit of at most (\d+) gates", g["title"])
            if not m or "%s:%s" % (m[1], m[2]) not in snok: continue
        if f == "value-rep" and not (type(g.get("value_max")) is int and g["value_max"] <= (int(os.environ.get("VALUE_REP_KMAX", "11")) if box_up() else min(10, int(os.environ.get("VALUE_REP_KMAX", "11"))))): continue   # k = 11 is grayboy_gen: box only (box down: k <= 10, rep_value_gen runs locally)
        #   # k <= value_max; grayboy_gen k = 11 (Harness2 2026-12-02: ~11 min on the box, 5.3-5.4 GB), rep_value_gen signed k = 10 6.2 GB / 32 s (Harness2, Eklund's 123890 table); k = 11+ passed 12 GB (Harness4 2026-12-01)
        if f == "value-rep-not":
            if not box_up(): continue   # the root split is fitted on the box (Harness4 2026-12-02: a witness kept while the box is out of stock would lease units that fail rc 2)
            m = re.search(r"table (\d+) needs", g["title"])
            try: w = json.load(open(os.path.join(LEASES, "valuenot", m[1] + ".json")))
            except Exception: continue
            nots = sum(1 for op, _ in w.get("gates", []) if str(op).lower() == "not"); kw = len(w.get("gates", []))
            if nots > 1 or not 1 <= kw <= min(int(os.environ.get("NC_KMAX", "11")), g["value_max"] if type(g.get("value_max")) is int else 99): continue
        if f == "twonot":
            sys.path.insert(0, HERE); import twonot_gen as TN
            if TN.chain(int(re.search(r"table (\d+)", g["title"])[1])) is None: continue   # false: one NOT suffices
        if f == "notsave":
            if nsok is None: nsok = notsave_ok(board)
            m = re.search(r"(four|five)-input monotone function with truth table (\d+)", g["title"])
            if ("5" if m[1] == "five" else "4", m[2]) not in nsok: continue
        if reserved:
            if g.get("reason") != "reserved" or g.get("offerable") is True: continue
            tag = f + " reserved"
        elif g.get("offerable") is True: tag = "value6pre" if f == "value6" and re.search(r"table (\d+)", g["title"])[1] in (pre if pre is not None else value6_pre()) else f
        elif soon and epoch(g.get("frees_at")) is not None and 0 <= epoch(g.get("frees_at")) - now <= 600: tag = f + " soon"
        else: continue
        out.append(((g.get("points") or 0) + boost, gid, tag))
    return sorted(out, key=lambda r: (-r[0], r[1]))

def demo():
    os.environ["SIDE_NOT_RACE_N"] = "0"   # the demo never starts a background race measurer
    os.environ["BOARD_WATCH_GIT"] = "0"   # no git fetch / ls-tree: merged ids are passed by hand below
    b = {"gaps": [
        {"id": "L-meta-1", "title": "One-a-side promise: the 4 by 6 bipartite graph with mask 9 has a fan-in-two AND/OR circuit of at most 12 gates", "points": 40, "offerable": True},
        {"id": "L-meta-2", "title": "The two-lit function of the graph H on 6 points with mask 5 on shared wires has an AND/OR/NOT circuit of fan-in two with at most 9 gates", "points": 60, "offerable": True},
        {"id": "L-meta-3", "title": "It is false that: At fan-in two, one NOT gate saves nothing on edges 0-1", "points": 90, "offerable": True},
        {"id": "L-meta-4", "title": "At fan-in two, one NOT gate saves nothing on edges 0-1 2-3", "points": 30, "offerable": False, "frees_at": "1970-01-01T00:21:40.000Z"},
        {"id": "L-meta-5", "title": "At fan-in two, one NOT gate saves nothing on edges 0-1", "points": 50, "offerable": True},
        {"id": "L-meta-6", "title": "The 5 by 5 graph with mask 7 is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most 8 gates", "points": 70, "offerable": True},
        {"id": "L-meta-8", "title": "The six-input function with table 12885295103 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 105, "offerable": True},
        {"id": "L-meta-9", "title": "The six-input function with table 16755827685242472576 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 134, "offerable": True},
        {"id": "L-meta-10", "title": "The 7-input function with table 340282365574059700407286202046028447744 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 102, "offerable": True},
        {"id": "L-meta-7", "title": "Table 2: for the monotone six-input f with table 1 * 2^32 + 3: each AND/OR/NOT circuit ...", "points": 80, "offerable": True}]}
    r = pick(b, {"L-meta-5"}, soon=True, now=1000, vok={"12885295103"}, t2ok={str(2 ** 32 + 3)}, v7ok={"340282365574059700407286202046028447744": "fail"})   # 77161's table (k >= 9) not in the cache: never offered
    assert [x[1] for x in r] == ["L-meta-8", "L-meta-7", "L-meta-2", "L-meta-1", "L-meta-4"], r
    assert r[4][2] == "onenot-pos soon" and r[1][2] == "table2" and r[0][2] == "value6"
    assert [x[1] for x in pick(b, set(), now=1000, vok={"12885295103"}, t2ok=set(), v7ok={}, merged={"L-meta-8"})].count("L-meta-8") == 0   # already on upstream/main: never offered
    assert [x[2] for x in pick({"gaps": [{"id": "L-meta-9", "title": "Six-input truth table 123 has an AND/OR/NOT circuit with at most 12 gates", "points": 30, "offerable": True}]}, set(), now=1000, merged=set())] == ["table-upper"]
    tw = [{"id": "L-meta-131322", "title": "Six-input table 12514939328135167747 requires at least two NOT gates", "points": 30, "offerable": True},
          {"id": "L-meta-131323", "title": "Six-input table 6148914691236517205 requires at least two NOT gates", "points": 30, "offerable": True}]   # NOT x0: false
    assert [x[1:] for x in pick({"gaps": tw}, set(), now=1000, merged=set())] == [("L-meta-131322", "twonot")]
    r2 = pick(b, set(), now=1000, vok={"12885295103", "16755827685242472576"}, t2ok=set(), v7ok={}, pre={"16755827685242472576"})   # a kept pre-built file: family value6pre, the others stay value6
    assert {x[1]: x[2] for x in r2 if x[1] in ("L-meta-8", "L-meta-9")} == {"L-meta-8": "value6", "L-meta-9": "value6pre"}, r2
    bb = {"gaps": [{"id": "L-meta-31", "title": "The six-input function with table 5 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 100, "offerable": True, "value_max": 11},
                   {"id": "L-meta-32", "title": "The six-input function with table 6 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 100, "offerable": True, "value_max": 12},
                   {"id": "L-meta-33", "title": "The six-input function with table 7 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 100, "offerable": True, "value_max": 9}]}
    rb = pick(bb, set(), now=1000, vok=set(), t2ok=set(), v7ok={}, pre=set(), seen={"7"})   # unmeasured and value_max <= 11: offered blind; 12 stays gated; a table the cache measured (even big) too
    assert [x[1] for x in rb] == ["L-meta-31"], rb
    sn = "Side-five table 24692207: an AND/OR/NOT circuit of at most %d gates, fan-in two, earlier wires, right on one row and one column"
    assert family(sn % 11) == "side-not" and family(sn % 7) == "side-not" and family(sn % 18) == "side-not"
    assert family("Relation 48573 on 4 classes: the 0/1 points of its hull modulo 2 are not exactly the relation") == "hull"
    assert family("Relation 15 on 2 classes: the 0/1 points of its hull modulo 4 are exactly the relation") == "hull"
    import tempfile
    global RV_TSV
    o_rv = RV_TSV
    with tempfile.TemporaryDirectory() as d:   # 6x6 AND/OR value titles: offered only at a cached / measured k <= REP_VALUE_KMAX
        RV_TSV = os.path.join(d, "rv.tsv"); open(RV_TSV, "w").write("6:123015106 10 x\n6:364693565 big x\n")
        tt = "Six-by-six table %d on one active row and one active column needs exactly VALUE AND/OR gates of fan-in at most two, each reading earlier wires. No NOT."
        rb2 = {"gaps": [{"id": "L-meta-124088", "title": tt % 123015106, "offerable": True}, {"id": "L-meta-124097", "title": tt % 364693565, "offerable": True}]}
        assert family(rb2["gaps"][0]["title"]) == "value-rep-andor" and value_rep_ok(rb2, todo_max=0) == {"L-meta-124088"}
        real_box_up = box_up; globals()["box_up"] = lambda max_age=180: True
        rb2["gaps"][1]["value_max"] = 14; assert value_rep_ok(rb2, todo_max=0) == {"L-meta-124088", "L-meta-124097"}   # value_max <= 14: sixval_gen's reach
        rb2["gaps"][1]["value_max"] = 15; assert value_rep_ok(rb2, todo_max=0) == {"L-meta-124088"}
        rb2["gaps"][1]["value_max"] = 14; globals()["box_up"] = lambda max_age=180: False   # the box held / down: sixval_gen (k > 10) is not offered
        assert value_rep_ok(rb2, todo_max=0) == {"L-meta-124088"}; globals()["box_up"] = lambda max_age=180: True; rb2["gaps"][1]["value_max"] = 15
        global SV_TSV
        o_sv = SV_TSV; SV_TSV = os.path.join(d, "sv.tsv")
        for v, want in (("13", {"L-meta-124088", "L-meta-124097"}), ("14", {"L-meta-124088", "L-meta-124097"}), ("15", {"L-meta-124088"}),
                        ("none", {"L-meta-124088"}), ("timeout", {"L-meta-124088"})):
            open(SV_TSV, "w").write("6:364693565 timeout x\n6:364693565 %s y\n" % v)   # last line wins
            assert value_rep_ok(rb2, todo_max=0) == want, v
        SV_TSV = o_sv
    RV_TSV = o_rv
    globals()["box_up"] = real_box_up
    global HULL_TSV
    o_h = HULL_TSV
    with tempfile.TemporaryDirectory() as d:   # 3632's relation (48573 on 4 classes, mod 2) has a bigger hull: only the refute is true
        HULL_TSV = os.path.join(d, "h.tsv")
        hb = {"gaps": [{"id": "L-lib-3631", "title": "Relation 48573 on 4 classes: the 0/1 points of its hull modulo 2 are exactly the relation", "offerable": True},
                       {"id": "L-lib-3632", "title": "Relation 48573 on 4 classes: the 0/1 points of its hull modulo 2 are not exactly the relation", "offerable": True},
                       {"id": "L-lib-3511", "title": "Relation 15 on 2 classes: the 0/1 points of its hull modulo 2 are exactly the relation", "offerable": True},
                       {"id": "L-lib-4409", "title": "Relation 126 on 3 classes differs from the set of 0/1 points of its hull modulo 2", "offerable": True},
                       {"id": "L-lib-4451", "title": "Relation 29262 on 4 classes equals the set of 0/1 points of its hull modulo 2", "offerable": True}]}
        assert family(hb["gaps"][3]["title"]) == family(hb["gaps"][4]["title"]) == "hull"
        assert hull_true(hb) == {"L-lib-3632", "L-lib-3511", "L-lib-4409"}   # 4451 (equals) is false: point 0 is in its hull
        assert "48573 4 2 bigger" in open(HULL_TSV).read() and hull_true(hb, budget=0) == {"L-lib-3632", "L-lib-3511", "L-lib-4409"}   # from the cache
    HULL_TSV = o_h
    assert family(sn % 8) is None and family("It is false that: " + sn % 11) is None and family((sn % 11).replace("an AND", "no AND")) is None
    rb = {"gaps": [{**b["gaps"][0], "offerable": False, "reason": "reserved"}, {**b["gaps"][1], "offerable": False, "reason": "at_cap"}, b["gaps"][4]]}
    assert [(x[1], x[2]) for x in pick(rb, set(), reserved=True, vok=set(), t2ok=set(), v7ok={})] == [("L-meta-1", "one-a-side reserved")]
    sb = {"gaps": [{"id": "L-meta-%d" % i, "title": sn % k, "points": 30, "offerable": True} for i, k in ((21, 11), (22, 7), (23, 12))]}
    sb["gaps"][0]["title"] = sb["gaps"][0]["title"].replace("24692207", "24619299"); sb["gaps"][2]["title"] = sb["gaps"][2]["title"].replace("24692207", "17114309")
    assert [x[1] for x in pick(sb, set(), snok={"24619299:11", "24692207:7"})] == ["L-meta-21", "L-meta-22"]   # 17114309:12 not measured ok
    import tempfile
    global SN_TSV
    o_sn = SN_TSV
    with tempfile.TemporaryDirectory() as d:   # measured by liverep: 17114309 (116160's table) has no AND/OR circuit of <= 12; k = 7 needs no measure
        SN_TSV = os.path.join(d, "sn.tsv")
        ok = side_not_ok(sb, todo_max=3)
        ok = side_not_ok(sb, todo_max=3, race=False)
        assert "24692207:7" in ok and "17114309:12" not in ok, ok
        open(SN_TSV, "a").write("17114309:12 sat 2026-12-01T14:00:00Z\n")   # the race found a circuit: offered
        assert "17114309:12" in side_not_ok(sb, todo_max=0, race=False)
        open(SN_TSV, "a").write("17114309:12 timeout 2026-12-01T14:01:00Z\n")
        assert "17114309:12" not in side_not_ok(sb, todo_max=0, race=False)
        assert "17114309:12 none" in open(SN_TSV).read()
    SN_TSV = o_sn
    assert "L-meta-1" not in [x[1] for x in pick(rb, set(), vok=set(), t2ok=set(), v7ok={})]   # never offered as a lease target
    assert "L-meta-9" not in [x[1] for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={})] and "L-meta-8" not in [x[1] for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={})]
    import tempfile
    global T2_TSV, LEASES
    o_tsv, o_le = T2_TSV, LEASES
    with tempfile.TemporaryDirectory() as d:   # M = 14 only while box.up is fresh (dek_fit compiles on the box)
        T2_TSV, LEASES = os.path.join(d, "t.tsv"), d
        open(T2_TSV, "w").write("111 14 x\n222 13 x\n")
        assert table2_ok({}) == {"222"}
        open(os.path.join(d, "box.up"), "w").close()
        assert table2_ok({}) == {"111", "222"}
    T2_TSV, LEASES = o_tsv, o_le
    vb = {"gaps": [{"id": "L-meta-811", "title": "On one active row and one active column, table 15862817 needs exactly VALUE AND/OR/NOT gates of fan-in at most two", "offerable": True, "points": 103, "value_max": 9},
                   {"id": "L-meta-812", "title": "On one active row and one active column, table 26988014 needs exactly VALUE AND/OR/NOT gates of fan-in at most two", "offerable": True, "points": 121, "value_max": 20}]}
    assert [x[1] for x in pick(vb, set(), vok=set(), t2ok=set(), v7ok={})] == ["L-meta-811"]   # value_max 20 > VALUE_REP_KMAX: not offered
    nb = {"gaps": [{"id": "L-meta-801", "title": "At most two NOT gates save nothing on the five-input monotone function with truth table 2827520128, fan-in-two AND/OR/NOT lists", "offerable": True, "points": 40},
                   {"id": "L-meta-802", "title": "At most one NOT gate saves nothing on the four-input monotone function with truth table 59520 (hex e880), fan-in-two AND/OR/NOT lists", "offerable": True, "points": 30},
                   {"id": "L-meta-803", "title": "At most one NOT gate saves nothing on the four-input monotone function with truth table 61152 (hex eee0), fan-in-two AND/OR/NOT lists", "offerable": True, "points": 30}]}
    with tempfile.TemporaryDirectory() as d:   # notsave: M 7 (five inputs) and 3 (four) offered, 7 (four) not; M measured once
        global NS_TSV
        o_ns = NS_TSV; NS_TSV = os.path.join(d, "ns.tsv")
        assert notsave_ok(nb) == {("5", "2827520128"), ("4", "61152"), ("4", "59520")}   # four-input M = 7: the lift
        os.environ["NOTSAVE4_MAX"] = "3"; assert ("4", "59520") not in notsave_ok(nb); del os.environ["NOTSAVE4_MAX"]
        assert sorted(x[1] for x in pick(nb, set(), vok=set(), t2ok=set(), v7ok={})) == ["L-meta-801", "L-meta-802", "L-meta-803"]
        assert len(open(NS_TSV).read().split("\n")) == 4
        NS_TSV = o_ns
    assert "L-meta-7" not in [x[1] for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={})]   # Table 2 with M unmeasured or out of 9..13: never offered
    T10 = "340282365574059700407286202046028447744"
    assert [(x[0], x[1]) for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={T10: "ok"}) if x[2] == "value7"] == [(1102, "L-meta-10")]   # ok first
    assert [(x[0], x[1]) for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={}, wits7={T10}) if x[2] == "value7"] == [(102, "L-meta-10")]   # monotone, not judged, witness kept: offered
    assert not [x for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={}, wits7=set()) if x[2] == "value7"]   # no witness, no value_max: not offered
    b3 = {"gaps": [dict(g, value_max=vm, id="L-meta-%d" % (20 + vm)) for g in b["gaps"] if g["id"] == "L-meta-10" for vm in (10, 19)]}
    assert [x[1] for x in pick(b3, set(), vok=set(), t2ok=set(), v7ok={}, wits7=set()) if x[2] == "value7"] == ["L-meta-30"]   # no witness: value_max 10 offered, 19 not
    assert [x[1] for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={T10: "err"}, wits7={T10}) if x[2] == "value7"] == ["L-meta-10"]
    for st in ("fail", "nomono", "nocole", "nowit", "big", "heavy", "gtmax"):
        assert not [x for x in pick(b, set(), vok=set(), t2ok=set(), v7ok={T10: st}) if x[2] == "value7"], st
    b2 = {"gaps": [{"id": "L-meta-11", "title": "The 7-input function with table 3 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 172, "offerable": True}]}
    assert not pick(b2, set(), vok=set(), t2ok=set(), v7ok={})   # table 3 = x0 AND NOT ... not monotone, not judged: not offered
    b3 = {"gaps": [{"id": "L-meta-12", "title": "Fresh family 3 of 4", "points": 33, "offerable": True}]}
    assert not pick(b3, set(), vok=set(), t2ok=set(), v7ok={}, shapes=set())   # an uncovered title: never offered
    assert [(x[1], x[2]) for x in pick(b3, set(), vok=set(), t2ok=set(), v7ok={}, shapes={"Fresh family N of N"})] == [("L-meta-12", "shape")]
    T7 = "311916375787268083700097033990675417224"   # 114407's table (k = 11)
    b4 = {"gaps": [{"id": "L-meta-114407", "title": "Increasing seven-input function with table %s: each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger" % T7, "points": 39, "offerable": True}]}
    assert [(x[0], x[2]) for x in pick(b4, set(), vok=set(), t2ok=set(), v7ok={}, wits7={T7})] == [(39, "table2-7")]   # witness kept: offered
    assert not pick(b4, set(), vok=set(), t2ok=set(), v7ok={}, wits7=set())                                    # no witness: not offered
    assert [x[0] for x in pick(b4, set(), vok=set(), t2ok=set(), v7ok={T7: "ok"}, wits7=set())] == [1039]          # compiled ok: first
    assert [x[0] for x in pick(b4, set(), vok=set(), t2ok=set(), v7ok={T7: "gtmax"}, wits7={T7})] == [39]          # a value unit's gtmax: not this family's
    for st in ("fail", "nomono", "nocole", "nowit", "nowit11", "big", "heavy"):
        assert not pick(b4, set(), vok=set(), t2ok=set(), v7ok={T7: st}, wits7={T7}), st
    print("board_watch demo ok")

if __name__ == "__main__":
    a = sys.argv[1:]
    if "--demo" in a: demo(); sys.exit(0)
    rows = pick(json.load(sys.stdin), held(), "--soon" in a)
    for p, gid, tag in rows[:int(a[a.index("--max") + 1]) if "--max" in a else None]:
        print(gid, p, tag)
