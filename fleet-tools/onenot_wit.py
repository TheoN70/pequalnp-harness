#!/usr/bin/env python3
"""onenot_wit.py: a k-gate fan-in-two circuit with at most one NOT representing an n x n table on the one-a-side promise rows
(left u = wire u, right v = wire n + v), for the value family "Six-by-six table T needs exactly VALUE AND/OR/NOT gates with
at most one NOT …" (Orchestrator 2026-12-01). The circsat race with NOT on 12 inputs / 36 rows does not find these at k 11-13;
koolkao's 11-gate witness (open-goat/pequalnp-proofs#135831, table 8729710586) negates an OR of three inputs (x3 | (y0 | y2)),
whose partial OR is reused. So the search is structured: for every small input set S (|S| <= SMAX) and OR chain over it,
the chain's partial ORs and the negated chain h are extra inputs of a NOT-free AND/OR circuit (circsat --no-not, far easier),
within k - (|S| - 1) - 1 gates. Total = chain + NOT + the rest. |S| = 0: no NOT (plain AND/OR).

usage: sat-venv/bin/python -I onenot_wit.py <table> [n] [kmax] [--json]   |   --demo
Prints "k=K nots=N S=… gates=[…]" for the least k it finds (down from kmax), or "none".
"""
import itertools, json, os, sys, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import circsat, circuit2lean as c2l

def points(n, T):
    """the promise rows as input vectors (2n inputs) and their values"""
    return [([int(i == u or i == n + v) for i in range(2 * n)], T >> (n * u + v) & 1) for u in range(n) for v in range(n)]

def chains(S):
    """OR chains over S: |S| = 1 none, 2 one, 3 three (which pair first), 4+: fixed order"""
    S = list(S)
    if len(S) <= 2: return [S]
    if len(S) == 3: return [[S[a], S[b], S[c]] for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0))]
    return [S]

def try_set(pts, n2, S, chain, budget, secs):
    """extended inputs: the 2n inputs, the chain's ORs (len(S) - 1), NOT of the last; circsat --no-not within budget"""
    vec = [list(x) for x, _ in pts]
    ext = []   # gates of the prefix, as (op, a, b) on wire numbers of the real circuit
    if S:
        w = chain[0]
        for s in chain[1:]:
            for x in vec: x.append(x[w] | x[s])
            ext.append(("or", w, s)); w = len(vec[0]) - 1
        ext.append(("not", w, w))
        for x in vec: x.append(1 - x[w])
    N = len(vec[0])
    rows = [sum(b << i for i, b in enumerate(x)) for x in vec]
    if len(set(rows)) < len(rows): return None   # two promise points read the same: the table must agree there (it always does here)
    tab = sum(1 << r for r, (_, v) in zip(rows, pts) if v)
    if budget < 1: return None
    c = circsat.solve(N, budget, tab, rows, True)
    if not c: return None
    gates = [(op, a, b if op != "not" else a) for op, a, b in ext]   # prefix
    for op, args in c["gates"]: gates.append((op, args[0], args[1] if len(args) > 1 else args[0]))
    out = c["output"]
    return gates, out

def check(n, T, gates, out):
    for x, v in points(n, T):
        w = list(x)
        for op, a, b in gates: w.append(w[a] & w[b] if op == "and" else w[a] | w[b] if op == "or" else 1 - w[a])
        if w[out] != v: return False
    return sum(op == "not" for op, _, _ in gates) <= 1 and all(a < 2 * n + j and b < 2 * n + j for j, (_, a, b) in enumerate(gates))

def search(T, n=6, kmax=14, smax=None, secs=None):
    """least k found, down from kmax: for each k, |S| = 0 (AND/OR), 1, 2, 3; first hit wins"""
    smax = smax if smax is not None else int(os.environ.get("ONENOT_SMAX", "3"))
    pts, n2, best = points(n, T), 2 * n, None
    for k in range(kmax, 0, -1):
        hit = None
        for s in range(0, smax + 1):
            for S in itertools.combinations(range(n2), s):
                for ch in (chains(S) if S else [[]]):
                    r = try_set(pts, n2, S, ch, k - (len(S) - 1 if S else 0) - (1 if S else 0), secs)
                    if r and len(r[0]) <= k and check(n, T, *r): hit = r; break
                if hit: break
            if hit: break
        if not hit: break
        best = hit
    return best

def _one(args, q):
    pts, n2, S, ch, budget = args
    r = try_set(pts, n2, S, ch, budget, None)
    q.put((S, ch, r))

def hit_at(T, n, k, par, secs, smax, skip_plain=False):
    """any one-NOT (or NOT-free) circuit of <= k gates: every (S, chain) candidate in its own process, `par` at once, each cut at
    `secs` (an UNSAT candidate can take minutes); the first hit wins and the rest are stopped"""
    import multiprocessing as mp
    pts, n2 = points(n, T), 2 * n
    cands = ([] if skip_plain else [((), [])]) + [(S, ch) for s in range(1, smax + 1) for S in itertools.combinations(range(n2), s) for ch in chains(S)]
    q = mp.Queue(); run = {}; it = iter(cands); hit = None
    def start():
        try: S, ch = next(it)
        except StopIteration: return False
        b = k - (len(S) - 1 + 1 if S else 0)
        if b < 1: return True
        p = mp.Process(target=_one, args=((pts, n2, S, ch, b), q), daemon=True); p.start(); run[p] = time.time(); return True
    more = True
    while (more or run) and not hit:
        while more and len(run) < par: more = start()
        try:
            S, ch, r = q.get(timeout=0.5)
            if r and len(r[0]) <= k and check(n, T, *r): hit = r
        except Exception: pass
        for p, t0 in list(run.items()):
            if not p.is_alive() or time.time() - t0 > secs:
                if p.is_alive(): p.kill()
                p.join(); del run[p]
    for p in run: p.kill()
    return hit

def least_par(T, n=6, kmax=11, par=24, secs=15, smax=3):
    """the smallest k found: liverep's exact AND/OR circuit first (no NOT; at 15 s per candidate circsat --no-not missed
    123015106's AND/OR 10), then one-NOT candidates one gate below it, down while they hit. The kernel proves the signed
    lower bound; a k one too high only fails the compile."""
    import autosolve
    best, k = None, kmax
    c = autosolve.liverep(n, n, T, int(os.environ.get("ONENOT_ANDOR_MAX", "16")), int(os.environ.get("ONENOT_LIVE_S", "180")))
    if c:
        best = ([(op, a[0], a[1]) for op, a in c["gates"]], c["output"]); k = len(best[0]) - 1
    elif c is None: k = kmax   # liverep time-out: the one-NOT search from kmax (its |S| = 0 candidate stays in)
    else: k = int(os.environ.get("ONENOT_ANDOR_MAX", "16"))   # no AND/OR circuit of <= 16: try one-NOT below 17
    while k >= 1:
        r = hit_at(T, n, k, par, secs, smax if best is None else smax, skip_plain=best is not None)
        if not r: break
        best = r; k = len(r[0]) - 1
    return best

def wjson(gates, out):
    return {"gates": [[op, [a] if op == "not" else [a, b]] for op, a, b in gates], "output": out}

BOARD_TITLE = "Six-by-six table (\\d+) needs exactly VALUE AND/OR/NOT gates with at most one NOT"

def board_todo(L, nmax):
    """offerable titles of the family, newest id first, with no witness file and no earlier verdict in valuenot_k.tsv"""
    import re
    done = set()
    try: done = {l.split()[0] for l in open(os.path.join(L, "valuenot_k.tsv")) if l.strip()}
    except OSError: pass
    out = []
    for g in json.load(open(os.path.join(L, "board.json"))).get("gaps") or []:
        m = re.match(BOARD_TITLE, g.get("title") or "")
        if not m or g.get("offerable") is not True: continue
        T = m[1]
        if T in done or os.path.exists(os.path.join(L, "valuenot", T + ".json")): continue
        out.append((-int(re.search(r"(\d+)$", g["id"])[1]), int(T), g.get("value_max")))
    return [(T, vm) for _, T, vm in sorted(out)][:nmax]

def main(a):
    if a[:1] == ["--board"]:   # python3 -I onenot_wit.py --board [N]: N newest offerable tables, measured on the box (RRUN_BG=1);
        # a witness of <= NC_KMAX (11) gates goes to master/leases/valuenot/<T>.json (Harness2's board_watch offers the unit then),
        # every table gets a line `<T> k|none <utc>` in master/leases/valuenot_k.tsv
        import subprocess
        L = os.path.join(HERE, "..", "master", "leases"); nmax = int(a[1]) if len(a) > 1 else 8
        up = os.path.join(L, "box.up")
        if not (os.path.exists(up) and time.time() - os.path.getmtime(up) < 180): print("box down: no run"); return
        todo = board_todo(L, nmax)
        if not todo: print("nothing to measure"); return
        cmd = "; ".join("%s -I %s --par %d %d 24 15" % (os.path.join(HERE, "sat-venv", "bin", "python"), os.path.abspath(__file__), T, min(vm or 14, 14)) for T, vm in todo)
        r = subprocess.run([os.path.join(HERE, "rrun.sh"), "-m", "40G", "-t", "%dm" % (20 * len(todo) + 10), "--", "sh", "-c", cmd],
                           capture_output=True, text=True, env={**os.environ, "RRUN_BG": "1"})
        stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()); kmax = int(os.environ.get("NC_KMAX", "11")); n = 0
        for l in r.stdout.splitlines():
            t = l.split(" ", 4)
            if len(t) < 2 or not t[0].isdigit(): continue
            T, k = int(t[0]), (t[1][2:] if t[1].startswith("k=") else "none")
            if k.isdigit() and int(k) <= kmax and len(t) == 5:
                w = json.loads(t[4]); g = [(op, x[0], x[1] if len(x) > 1 else x[0]) for op, x in w["gates"]]
                if check(6, T, g, w["output"]): json.dump(w, open(os.path.join(L, "valuenot", "%d.json" % T), "w")); n += 1
            with open(os.path.join(L, "valuenot_k.tsv"), "a") as f: f.write("%d %s %s\n" % (T, k, stamp))
        print("measured %d tables, %d witnesses <= %d written (rrun rc %d)" % (len(todo), n, kmax, r.returncode)); return
    if a[:1] == ["--par"]:   # sat-venv/bin/python -I onenot_wit.py --par <table> [kmax] [par] [secs] [--out FILE]
        T = int(a[1]); kmax = int(a[2]) if len(a) > 2 else 11; par = int(a[3]) if len(a) > 3 else 24; secs = float(a[4]) if len(a) > 4 else 15
        t0 = time.time(); r = least_par(T, 6, kmax, par, secs, int(os.environ.get("ONENOT_SMAX", "3")))
        if not r: print("%d none %.0fs" % (T, time.time() - t0)); return
        gates, out = r
        print("%d k=%d nots=%d %.0fs %s" % (T, len(gates), sum(op == "not" for op, _, _ in gates), time.time() - t0, json.dumps(wjson(gates, out))))
        if "--out" in a: json.dump(wjson(gates, out), open(a[a.index("--out") + 1], "w"))
        return
    T = int(a[0]); n = int(a[1]) if len(a) > 1 and a[1].isdigit() else 6; kmax = int(a[2]) if len(a) > 2 and a[2].isdigit() else 14
    t0 = time.time(); r = search(T, n, kmax)
    if not r: print("none"); return
    gates, out = r
    print("k=%d nots=%d gates=%s out=%d %.0fs" % (len(gates), sum(op == "not" for op, _, _ in gates), json.dumps(gates), out, time.time() - t0))

def demo():
    """koolkao's set and chain for 8729710586 (#135831: NOT on x3 | (y0 | y2)): 11 gates with one NOT, none at 10 (~10 s)"""
    T = 8729710586; pts = points(6, T)
    r = try_set(pts, 12, [6, 8, 3], [6, 8, 3], 8, None)
    assert r and len(r[0]) == 11 and check(6, T, *r) and sum(op == "not" for op, _, _ in r[0]) == 1, r
    assert try_set(pts, 12, [6, 8, 3], [6, 8, 3], 7, None) is None
    w = wjson(*r); assert w["gates"][2] == ["not", [13]] and len(w["gates"][0][1]) == 2
    print("onenot_wit demo ok: 8729710586 at k = 11 with one NOT (koolkao's size), none at 10 on his set")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
