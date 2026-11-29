#!/usr/bin/env python3
"""value6_cache.py: lease-free k cache for the six-input value family, read by board_watch.py (family value6).
  python3 -I fleet-tools/value6_cache.py [-j 1] [--max N] [--board FILE]     fill master/leases/value6_k.tsv from the saved board
  python3 -I fleet-tools/value6_cache.py --demo
The table is in the title ("with table N"), so the answer is known before leasing (Orchestrator 2026-11-29). Per table, on
one `slots` core under capmem: the exact AND/OR/NOT size k by `live` mode 2 (exhaustive, NOT counted; 1-5 s, up to ~90 s
at 12; LIVE2_S 150); k <= 8: value6_gen.py --table writes the whole file (VALUE_BUDGET_S 150); k >= 9: the table is a Sol
value unit when it is monotone and its AND/OR size (`live` mode 0) is k (<= 12): sol_gen --value proves k = M in Lean.
Lines `<table> <status> <k> <bytes> <utc>`: ok (k <= 8, file fits) and sol (monotone, k = M in 9..12): board_watch offers
both; nofit (k <= 8, no chain fits 512 KiB), big (k >= 9 and not a Sol unit, or k > 12), err (measured again next run).
Lines of the first version (gt8, circsat s = 8 in 20 s) are measured again once. Offerable units first, best points first; tables already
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

def live(T, mode, hi):   # exact size by fleet-tools/live (mode 0 AND/OR, mode 2 AND/OR/NOT), None when not found in LIVE2_S
    r = run([os.path.join(HERE, "live"), "%016x" % T, "0x3f", str(mode), "0", "1", str(hi), "26"], int(os.environ.get("LIVE2_S", "150")))
    m = r and re.search(r"^N=(\d+) FOUND", r.stdout, re.M)
    return int(m.group(1)) if m else None

def monotone(T): return all(not T >> r & 1 or all(r >> i & 1 or T >> (r | 1 << i) & 1 for i in range(6)) for r in range(64))

def measure(T):
    k = live(T, 2, 12)
    if k is None: return ["big", "-", "-"]   # no circuit of <= 12 gates found (or LIVE2_S passed)
    if k >= 9:
        return ["sol", str(k), "-"] if monotone(T) and live(T, 0, k) == k else ["big", str(k), "-"]   # M = 12: roots cut in 8 parts, ~11 GB (78118)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, VALUE_BUDGET_S=os.environ.get("VALUE_BUDGET_S", "150"))
        r = run([PY, "-I", os.path.join(HERE, "value6_gen.py"), "--table", str(T), "--id", "L-meta-0", os.path.join(tmp, "x.lean")], 240, env)
        if r is None: return ["err", "-", "-"]
        m = re.search(r"^k=(\d+)", r.stdout, re.M)
        if r.returncode == 0 and m: return ["ok", m[1], str(os.path.getsize(os.path.join(tmp, "x.lean")))]
        m = re.search(r"^k=(\d+)", r.stderr, re.M)
        return ["nofit" if r.returncode == 2 else "err", m[1] if m else "-", "-"]

def tables(board):
    v = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if m: v.append((not x.get("offerable"), -(x.get("points") or 0), int(m[1])))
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
    have = {t: v for t, v in load().items() if v[0] in ("ok", "nofit", "sol", "big") and v[:2] != ["big", "12"]}   # err, v1's gt8 and the M = 12 "big" of 86e860a: measured again
    todo = [T for T in tables(board) if str(T) not in have][:mx]
    print("%d tables to measure (%d cached)" % (len(todo), len(have)), file=sys.stderr, flush=True)
    def one(T):
        res = measure(T)
        with open(TSV, "a") as f: f.write("%d %s %s\n" % (T, " ".join(res), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        print(T, *res, file=sys.stderr, flush=True)
    with ThreadPoolExecutor(j) as ex: list(ex.map(one, todo))

if __name__ == "__main__":
    main(sys.argv[1:])
