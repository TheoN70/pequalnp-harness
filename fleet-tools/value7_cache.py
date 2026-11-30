#!/usr/bin/env python3
"""value7_cache.py: lease-free cache for the seven-input value family (board_watch family value7; owner's order 2026-11-30).
  python3 -I fleet-tools/value7_cache.py [-j 8] [--max N] [--board FILE]     measure tables of the saved board
  python3 -I fleet-tools/value7_cache.py --demo                                 parsing / TSV logic only (no search)
The table is in the title, so the file can be built and COMPILED before leasing: per table, value7_gen.py --table writes the
file and its witness (lst AND/OR, k = its size), on the remote box through rrun.sh while it is up (-j jobs at once), else
locally on `slots` cores; then every file of the batch is compiled on the box by rcompile.sh (-m 16G, -p 20; first
sample: k = 9-11 all compiled, 3.7-4.1 GB, ~2 min; VALUE7_CACHE_COMPILE=0 skips it). Offerable tables first, best points first. Lines in
master/leases/value7_k.tsv: `<table> <status> <k> <bytes> <peak_kb> <utc>`:
  ok      the file compiled on the box (rc 0, no error; VALUE7_CACHE_COMPILE=0: as soon as value7_gen wrote it): witness kept in master/leases/value7/<table>.json, autosolve rebuilds the same file;
  heavy   it compiled, but its box peak passed V7_LOCAL_MAX_KB (11 GB): the local check (12G) would be OOM-killed; never offered
  fail    it did not compile (k above the true value, or the engine needs restriction bounds there), or past the cap;
  nomono  table not monotone (35 of 2,470 titles) and VALUE7_COLE=0 (default 1: measured once more by cole_gen.py, Cole's engine, NOT free; witness
          and rows kept in master/leases/value7/<table>.cole.json; autosolve picks the engine by the witness file kept);  nocole  cole_gen made no file;  nowit  lst found no AND/OR circuit;  err  measured again.
board_watch offers value7 units only for `ok` tables. Box down: witnesses are made locally, no compile, nothing marked ok.
"""
import json, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.realpath(__file__))
L = os.path.join(HERE, "..", "master", "leases")
TSV = os.path.join(L, "value7_k.tsv"); WD = os.path.join(L, "value7")
TITLE = re.compile(r"^The 7-input function with table (\d+) has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller$")
sys.path.insert(0, HERE)
from value7_gen import monotone

def log(*a): print(*a, file=sys.stderr, flush=True)
def now(): return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

def load(path=None):
    d = {}
    try:
        for l in open(path or TSV):
            t = l.split()
            if len(t) >= 2: d[t[0]] = t[1:]
    except OSError: pass
    return d

def box_up():
    f = os.path.join(L, "box.up")
    return os.path.exists(os.path.join(L, "box")) and os.path.exists(f) and time.time() - os.path.getmtime(f) < 180

def tables(board):
    v = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if m: v.append((not x.get("offerable"), -(x.get("points") or 0), int(m[1])))
    seen, out = set(), []
    for _, _, T in sorted(v):
        if T not in seen: seen.add(T); out.append(T)
    return out

def gen(T, d, box):
    """file + witness for T in d; returns (k, path, witness path) or (status, None, None)"""
    ident = "V_meta_%d" % (T % 10 ** 9)
    if not monotone(T):   # Harness4 2026-11-30: Cole's engine (cole_gen.py, NOT free); VALUE7_COLE=0 keeps them "nomono"
        if os.environ.get("VALUE7_COLE", "1") != "1": return "nomono", None, None
        out, wit = os.path.join(d, ident + ".lean"), os.path.join(d, ident + ".cole.json")
        cmd = [os.path.join(HERE, "sat-venv", "bin", "python"), "-I", os.path.join(HERE, "cole_gen.py"), "--table", str(T), "--n", "7",
               "--id", "L-meta-%d" % (T % 10 ** 9), "--witness-out", wit, out]
    else:
        out, wit = os.path.join(d, ident + ".lean"), os.path.join(d, ident + ".json")
        cmd = [sys.executable, "-I", os.path.join(HERE, "value7_gen.py"), "--table", str(T), "--id", "L-meta-%d" % (T % 10 ** 9), "--witness-out", wit, out]
    if box:
        r = subprocess.run([os.path.join(HERE, "rrun.sh"), "-m", "2G", "-t", "6m", "-o", "%s,%s" % (out, wit), "--"] + cmd,
                           capture_output=True, text=True, env=dict(os.environ, RRUN_NOSYNC="1"))
        if r.returncode == 76: box = False
    if not box:
        c = subprocess.run([os.path.join(HERE, "slots"), "1"], capture_output=True, text=True).stdout.strip()
        r = subprocess.run((["taskset", "-c", c] if c else []) + [os.path.join(HERE, "capmem"), "-m", "2G", "-t", "6m"] + cmd, capture_output=True, text=True)
    m = re.search(r"^k=(\d+) module=PEqualNP\.Outside\.(\S+)", r.stdout, re.M)
    if r.returncode in (2, 3) and wit.endswith(".cole.json"): return "nocole", None, None   # Cole's engine cannot (free-NOT size < k, or no sample)
    if r.returncode == 2: return "nowit", None, None
    if r.returncode or not m or not os.path.exists(out): return "err", None, None
    k = int(m[1]); f = os.path.join(d, m[2] + ".lean"); os.rename(out, f)
    return k, f, wit

def main(a):
    os.environ["RRUN_BG"] = "1"   # pre-lease cache jobs: logged rrun-bg / rcompile-bg, box_auto's idle clock skips them (Orchestrator 2026-11-30)
    global TSV
    if a == ["--demo"]:
        with tempfile.TemporaryDirectory() as d:
            TSV = os.path.join(d, "k.tsv")
            b = {"gaps": [{"title": "The 7-input function with table 340282365574059700407286202046028447744 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 102},
                          {"title": "The 7-input function with table 3 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": False, "points": 102},
                          {"title": "The six-input function with table 5 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True}]}
            ts = tables(b); assert ts == [340282365574059700407286202046028447744, 3], ts
            os.environ["VALUE7_COLE"] = "0"; assert gen(3, d, False)[0] == "nomono"; del os.environ["VALUE7_COLE"]
            open(TSV, "w").write("3 nomono - - - x\n9 err - - - x\n"); assert set(load()) == {"3", "9"}
        print("value7_cache demo ok"); return
    j = int(a[a.index("-j") + 1]) if "-j" in a else 8   # 24 parallel rrun ssh connections tripped the box sshd (MaxStartups 10): box.down, rcompile refused 5 min
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 10 ** 9
    board = json.load(open(a[a.index("--board") + 1] if "--board" in a else os.path.join(L, "board.json")))
    have = {t for t, v in load().items() if v[0] not in ("err", "big") and not (v[0] == "nomono" and os.environ.get("VALUE7_COLE", "1") == "1")}   # nomono: once more, by cole
    todo = [T for T in tables(board) if str(T) not in have][:mx]
    box = box_up()
    if not box and os.environ.get("VALUE7_CACHE_COMPILE", "1") == "1":   # nothing can be marked ok without the box: no local witnesses
        log("box down: nothing to compile, no run"); return
    if box: subprocess.run([os.path.join(HERE, "rrun.sh"), "--sync"], capture_output=True)   # the box must run this value7_gen.py
    log("%d tables to measure (%d cached), box %s" % (len(todo), len(have), "up" if box else "down"))
    if not todo: return
    os.makedirs(WD, exist_ok=True)
    d = tempfile.mkdtemp(prefix="v7c.", dir=os.environ.get("TMPDIR"))
    t0 = time.time()
    with ThreadPoolExecutor(j if box else 2) as ex: res = dict(zip(todo, ex.map(lambda T: gen(T, d, box), todo)))
    log("witnesses: %.0f s" % (time.time() - t0))
    files = {f: T for T, (k, f, w) in res.items() if f}
    comp = {}
    gate = os.environ.get("VALUE7_CACHE_COMPILE", "1") == "1"   # Orchestrator 2026-11-30: compile-gated (~600 tables/h on the box); 0 = ok on file written
    if files and box and gate:
        r = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", os.environ.get("V7_CAP", "16G"), "-p", "20", "-t", "40m"] + sorted(files),
                           capture_output=True, text=True)
        for m in re.finditer(r"^(\S+\.lean) rc=(\d+) peak_kb=(\S+) errors=(\d+)", r.stdout, re.M):
            comp[os.path.join(d, os.path.basename(m[1]))] = (int(m[2]), m[3], int(m[4]))   # rcompile prints basenames
        log("compile: %.0f s, %d results" % (time.time() - t0, len(comp)))
    with open(TSV, "a") as fo:
        for T, (k, f, w) in res.items():
            if not f: fo.write("%d %s - - - %s\n" % (T, k, now())); continue
            sz = os.path.getsize(f)
            if not gate:   # file written by value7_gen: ok (autosolve's local check is the test)
                os.replace(w, os.path.join(WD, ("%d.cole.json" if w.endswith(".cole.json") else "%d.json") % T)); fo.write("%d ok %d %d - %s\n" % (T, k, sz, now())); continue
            if f not in comp: fo.write("%d err %d %d - %s\n" % (T, k, sz, now())); continue   # box down / no result: again next run
            rc, peak, errs = comp[f]
            ok = rc == 0 and errs == 0
            # Harness4 2026-11-30: the local check runs at 12G (owner), and 104825 (k = 12) was OOM-killed there at 12.3 GB
            # private: a file whose box peak passes V7_LOCAL_MAX_KB (11 GB) is "heavy", never offered, never measured again
            st = "fail" if not ok else "heavy" if peak.isdigit() and int(peak) > int(os.environ.get("V7_LOCAL_MAX_KB", 11 * 1048576)) else "ok"
            if st == "ok": os.replace(w, os.path.join(WD, ("%d.cole.json" if w.endswith(".cole.json") else "%d.json") % T))
            fo.write("%d %s %d %d %s %s\n" % (T, st, k, sz, peak, now()))
    ok = sum(1 for f, c in comp.items() if c[0] == 0 and c[2] == 0) if gate else len(files)
    log("ok %d (%s), %d tables" % (ok, "compiled on the box" if gate else "files written", len(todo)))
    subprocess.run(["rm", "-rf", d])

if __name__ == "__main__":
    main(sys.argv[1:])
