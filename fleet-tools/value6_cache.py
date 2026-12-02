#!/usr/bin/env python3
"""value6_cache.py: lease-free k cache for the six-input value family, read by board_watch.py (family value6).
  python3 -I fleet-tools/value6_cache.py [-j 1] [--max N] [--board FILE]     fill master/leases/value6_k.tsv from the saved board
  python3 -I fleet-tools/value6_cache.py --demo
The table is in the title ("with table N"), so the answer is known before leasing (Orchestrator 2026-11-29). Per table, on
one `slots` core under capmem: the exact AND/OR/NOT size k by `live` mode 2 (exhaustive, NOT counted; 1-5 s, up to ~90 s
at 12; LIVE2_S 150); k <= 8: `ok` at once, no file built here (since 2026-12-02 the cache said ok only after value6_gen wrote the whole file, so a batch was taken by other handles before it was judged; autosolve builds the file after the lease: value6_gen, cole when it does not fit); k >= 9: the table is a Sol
value unit when it is monotone and its AND/OR size (`live` mode 0) is k (<= 12): sol_gen --value proves k = M in Lean.
Lines `<table> <status> <k> <bytes> <utc>`: ok (k <= 8), sol (monotone, k = M in 9..12) and nm (not monotone, k 9..11:
value6nm_gen.py): board_watch offers all three; nofit (k <= 8, no chain fits 512 KiB), big (k >= 9 and not a Sol unit, or k > 12), err (measured again next run).
Lines of the first version (gt8, circsat s = 8 in 20 s) are measured again once. Offerable units first, newest id first; tables already
in the file are skipped. Ran by hand or cron; one job per core (-j), at most --max tables a run.
"""
import json, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.realpath(__file__))
L = os.path.join(HERE, "..", "master", "leases")
TSV = os.path.join(L, "value6_k.tsv")
TITLE = re.compile(r"^The six-input function with table (\d+) has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller$")
PY = os.path.join(HERE, "sat-venv", "bin", "python")

def load(path=TSV):
    d = {}
    try:
        for l in open(path):
            t = l.split()
            if len(t) >= 2: d[t[0]] = t[1:]
    except OSError: pass
    return d

def core():
    r = subprocess.run([os.path.join(HERE, "slots"), "1"], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None

def run(cmd, t, env=None):
    c = core()
    pre = (["taskset", "-c", c] if c else []) + [os.path.join(HERE, "capmem"), "-m", "2G", "-t", "%ds" % (t + 30)]
    try: return subprocess.run(pre + ["timeout", str(t)] + cmd, capture_output=True, text=True, env=env)
    except Exception as e: return None

def live(T, mode, hi, t=None):   # exact size by fleet-tools/live (mode 0 AND/OR, mode 2 AND/OR/NOT), None when not found in t s (LIVE2_S)
    r = run([os.path.join(HERE, "live"), "%016x" % T, "0x3f", str(mode), "0", "1", str(hi), "26"], t or int(os.environ.get("LIVE2_S", "150")))
    m = r and re.search(r"^N=(\d+) FOUND", r.stdout, re.M)
    return int(m.group(1)) if m else None

def monotone(T): return all(not T >> r & 1 or all(r >> i & 1 or T >> (r | 1 << i) & 1 for i in range(6)) for r in range(64))

def chain4(T):   # rows p0 ⊆ p1 ⊆ p2 ⊆ p3 with T = 1, 0, 1, 0: every circuit has >= 2 NOT gates (Markov)
    b = lambda r: T >> r & 1
    for p0 in range(64):
        if not b(p0): continue
        for p1 in range(64):
            if p1 & p0 == p0 and p1 != p0 and not b(p1):
                for p2 in range(64):
                    if p2 & p1 == p1 and p2 != p1 and b(p2) and any(p3 & p2 == p2 and p3 != p2 and not b(p3) for p3 in range(64)): return True
    return False

K2_SINCE = "2026-12-02T14:50:23Z"   # install time: older "big -" lines are measured again
def k_by_freenot(T):
    """Orchestrator 2026-12-02: k = free-NOT size + 2 for a non-monotone table with a 4-point alternating chain (>= 2 NOTs),
    when lst finds a witness of that size (K2_LST_S 20 s per seed: 10 s missed witnesses under the loop's -j 10 load, K2_SEEDS seeds); else None. Seconds instead of a 25-min live mode 2."""
    fs = live(T, 1, 12, int(os.environ.get("K2_LIVE1_S", "60")))
    if fs is None or not chain4(T): return None
    for seed in range(1, int(os.environ.get("K2_SEEDS", "4")) + 1):
        t = int(os.environ.get("K2_LST_S", "20"))
        r = run([os.path.join(HERE, "lst"), "1", str(fs + 2), str(seed), str(t), "6", "0", str(T)], t + 5)
        if r and r.stdout.startswith("FOUND"): return fs + 2
    return None

def measure(T):
    # Orchestrator 2026-12-02 (101 offerable units, 91 tables unmeasured): a table whose k is past ~11 ran the full 150 s, 4 at a time, ~10 min a batch of 16;
    # non-monotone ones (nm needs k <= 11) now stop at LIVE2_NM_S (50 s), only a monotone table (sol at k = 12 needs ~90 s) gets the long cap
    k = live(T, 2, 12, None if monotone(T) else int(os.environ.get("LIVE2_NM_S", "50")))
    if k is None:   # no circuit of <= 12 gates found (or LIVE2_S passed)
        k2 = None if monotone(T) else k_by_freenot(T)
        return ["big", str(k2) if k2 else "-", "-"]
    if k >= 9:
        if not monotone(T) and k <= 11: return ["nm", str(k), "-"]   # value6nm_gen.py (Harness4 2026-12-02: the merged V_meta_76702 engine; binate k 9-11 ~255 KB, ~80 s / 3.5 GB)
        return ["sol", str(k), "-"] if monotone(T) and live(T, 0, k) == k else ["big", str(k), "-"]   # M = 12: roots cut in 8 parts, ~11 GB (78118)
    return ["ok", str(k), "-"]   # k <= 8: offered at once; the file (value6_gen, cole for the tables it does not fit) is built by autosolve after the lease (Orchestrator 2026-12-02)

def tables(board):
    v = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if m:
            n = re.search(r"(\d+)$", x.get("id", "")); v.append((not x.get("offerable"), -(int(n[1]) if n else 0), int(m[1])))   # offerable first, newest id first (Orchestrator 2026-12-02: 14 tables judged after another handle took them)
    seen, out = set(), []
    for _, _, T in sorted(v):
        if T not in seen: seen.add(T); out.append(T)
    return out

def main(a):
    if a == ["--demo"]:
        global TSV
        with tempfile.TemporaryDirectory() as d:
            TSV = os.path.join(d, "k.tsv")
            b = {"gaps": [{"title": "The six-input function with table 16909515401401501832 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 100},
                          {"title": "Something else", "offerable": True}]}
            ts = tables(b); assert ts == [16909515401401501832], ts
            res = measure(ts[0]); assert res[:2] == ["ok", "6"], res
            res = measure(16908976460885655552); assert res[:2] == ["sol", "10"], res   # L-meta-77959: monotone, k = M = 10
        print("value6_cache demo ok"); return
    j = int(a[a.index("-j") + 1]) if "-j" in a else 1
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 10 ** 9
    board = json.load(open(a[a.index("--board") + 1] if "--board" in a else os.path.join(L, "board.json")))
    have = {t: v for t, v in load().items() if v[0] in ("ok", "nofit", "sol", "big", "nm") and v[:2] != ["big", "12"]
            and not (v[0] == "big" and v[1] in ("9", "10", "11"))
            and not (v[:2] == ["big", "-"] and v[-1] < K2_SINCE)}   # "big -" before k_by_freenot: measured again (k = free-NOT + 2)   # big k 9-11 before value6nm (2026-12-02): measured again (non-monotone -> nm)   # err, v1's gt8 and the M = 12 "big" of 86e860a: measured again
    seen = load(); redo = lambda T: str(T) in seen and str(T) not in have   # lines measured again (big 9-11, big 12): after every table with no line (the loop picked those first and starved the new batch)
    todo = sorted((T for T in tables(board) if str(T) not in have), key=redo)[:mx]   # stable: offerable newest first inside each group
    print("%d tables to measure (%d cached)" % (len(todo), len(have)), file=sys.stderr, flush=True)
    def one(T):
        res = measure(T)
        with open(TSV, "a") as f: f.write("%d %s %s\n" % (T, " ".join(res), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        print(T, *res, file=sys.stderr, flush=True)
    with ThreadPoolExecutor(j) as ex: list(ex.map(one, todo))

if __name__ == "__main__":
    main(sys.argv[1:])
