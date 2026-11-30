#!/usr/bin/env python3
"""cole_engine.py: Python port of the `search` of Cole's merged value engine (L_meta_70857, open-goat/pequalnp-proofs
#75192, and ~2,000 merged siblings using `bound_from_search`): W = BitVec 256, bit i < 128 = the value at the i-th
true point, bit 128 + i = at the i-th false point (pair i); goal = high 128 ones; sep x = pairs that x
separates; `search n inputs` = some sublist of the inputs, of length <= n+1, separating all 128 pairs, from which the
optimized backward run reaches [goal] or [~goal] in n binary steps (NOT free). search n = False is what the kernel checks.
Memoised on the multiset of the list (the Lean `pairs` enumeration covers every pair, so the result only depends on it).
  python3 -I cole_engine.py --demo     70857's merged rows: search 7 = False (checks the port against the merged file)
"""
import functools, re, sys

M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
GOAL = M128 << 128
NGOAL = M128

def sep(x): return ((x >> 128) ^ x) & M128

def ops(x, y): return (x & y, x | y, x & ~y & M256, y & ~x & M256)

def search(n, inputs):
    sys.setrecursionlimit(100000)
    @functools.lru_cache(maxsize=None)
    def opt(k, extra, ws):          # ws: sorted tuple (a multiset)
        if ws == (GOAL,) or ws == (NGOAL,): return True
        if k == 0: return False
        L = len(ws)
        for i in range(L):
            for j in range(i + 1, L):
                a, b = ws[i], ws[j]
                r = ws[:i] + ws[i + 1:j] + ws[j + 1:]
                base = 0
                for w in r: base |= sep(w)
                sa, sb = sep(a), sep(b)
                for w in ops(a, b):
                    v = sep(w) | base
                    if v == M128 and opt(k - 1, extra, tuple(sorted((w,) + r))): return True
                    if extra:
                        if (v | sa) == M128 and opt(k - 1, extra - 1, tuple(sorted((w, a) + r))): return True
                        if (v | sb) == M128 and opt(k - 1, extra - 1, tuple(sorted((w, b) + r))): return True
                    if extra >= 2 and (v | sa | sb) == M128 and opt(k - 1, extra - 2, tuple(sorted((w, a, b) + r))): return True
        return False
    m = len(inputs)
    for mask in range(1 << m):
        ws = [inputs[i] for i in range(m) if mask >> i & 1]
        if len(ws) > n + 1: continue
        c = 0
        for w in ws: c |= sep(w)
        if c != M128: continue
        if opt(n, n + 1 - len(ws), tuple(sorted(ws))): return True
    return False

def cost(n, inputs, cap=10 ** 8):
    """nodes the KERNEL visits for `search n inputs` (no memo: every (pair, op, keep) branch the Lean `optimized` takes, as
    `decide +kernel` evaluates it; `any` stops at the first true, so a rejecting search visits all). Stops at cap."""
    cnt = [0]
    def opt(k, extra, ws):
        cnt[0] += 1
        if cnt[0] > cap: raise OverflowError
        if len(ws) == 1 and ws[0] in (GOAL, NGOAL): return True
        if k == 0: return False
        L = len(ws)
        for i in range(L):
            for j in range(i + 1, L):
                a, b = ws[i], ws[j]; r = ws[:i] + ws[i + 1:j] + ws[j + 1:]
                base = 0
                for w in r: base |= sep(w)
                sa, sb = sep(a), sep(b)
                for w in ops(a, b):
                    v = sep(w) | base
                    if v == M128 and opt(k - 1, extra, [w] + r): return True
                    if extra:
                        if (v | sa) == M128 and opt(k - 1, extra - 1, [w, a] + r): return True
                        if (v | sb) == M128 and opt(k - 1, extra - 1, [w, b] + r): return True
                    if extra >= 2 and (v | sa | sb) == M128 and opt(k - 1, extra - 2, [w, a, b] + r): return True
        return False
    m = len(inputs)
    try:
        for mask in range(1 << m):
            ws = [inputs[i] for i in range(m) if mask >> i & 1]
            cnt[0] += 1
            if len(ws) > n + 1: continue
            c = 0
            for w in ws: c |= sep(w)
            if c != M128: continue
            if opt(n, n + 1 - len(ws), ws): return cnt[0]
    except OverflowError: return None
    return cnt[0]

def columns(n, true_pts, false_pts):
    """the n input words for 128 pairs (true_pts[i], false_pts[i]): bit i = x_j at the true point, bit 128+i = at the false
    point (sample_ok: target(point of column k) = (~~~goal)[k], true for k < 128; sep pairs bit i with bit 128+i)."""
    ws = []
    for j in range(n):
        w = 0
        for i in range(128):
            if false_pts[i] >> j & 1: w |= 1 << (128 + i)
            if true_pts[i] >> j & 1: w |= 1 << i
        ws.append(w)
    return ws

def parse_rows(src):
    line = [l for l in src.split("\n") if l.startswith("def rows")][0]
    return [int("".join(re.findall(r"0x([0-9a-f]+)#64", m.group(1))), 16) for m in re.finditer(r"\(([^()]*?): BitVec 256\)", line)]

if __name__ == "__main__":
    if "--demo" in sys.argv:
        import os, subprocess, time
        here = os.path.dirname(os.path.realpath(__file__))
        src = subprocess.run(["git", "-C", os.path.join(here, "..", "..", "pequalnp-proofs"), "show",
                              "upstream/main:lean/PEqualNP/Outside/V_meta_70857__k8.lean"], capture_output=True, text=True).stdout
        rows = parse_rows(src); T = 16909548206361200768
        for k in range(256):    # sample_ok: target(point of column k) = (~~~goal)[k]: true for k < 128
            p = sum((rows[i] >> k & 1) << i for i in range(6))
            assert (T >> p & 1) == (k < 128), k
        t0 = time.time(); r7 = search(7, rows); print("search 7 =", r7, "%.1fs" % (time.time() - t0))
        t0 = time.time(); r8 = search(8, rows); print("search 8 =", r8, "%.1fs" % (time.time() - t0))
        assert r7 is False and r8 is True
        print("demo OK")
