#!/usr/bin/env python3
"""sideprog.py: least number of union / intersection gates building a set T of Fin n x Fin n from the free one-sided sets
{p | p.1 ∈ a} and {p | p.2 ∈ a} (a any subset of Fin n): the Side-five "no program of at most k union and intersection
gates over free one-sided sets" family (L-meta-61423: `gs.foldl` closure, start = all one-sided sets).
Exact by SAT (sat-venv python-sat, CaDiCaL): k gates, each picks two sources (a one-sided set or an earlier gate) and ∩ / ∪;
wire values on the n*n points; the last gate equals T (an earlier gate equal to T: pad with T ∪ T, so "<= k" = "exactly k").
usage: sat-venv/bin/python sideprog.py <table> [n=5] [kmax=12]   prints `k=K SAT|UNSAT` up to the first SAT, then the program
       sat-venv/bin/python sideprog.py --demo
"""
import itertools, sys
from pysat.solvers import Cadical153

def atoms(n):
    out = {}
    for a in range(1 << n):
        out[sum(1 << (n * i + j) for i in range(n) for j in range(n) if a >> i & 1)] = ("row", a)
        out[sum(1 << (n * i + j) for i in range(n) for j in range(n) if a >> j & 1)] = ("col", a)
    return out   # distinct sets only (row ∅ = col ∅, row full = col full)

def solve(T, n, k):
    """a program of exactly k gates whose last gate is T, or None (UNSAT)"""
    A = list(atoms(n).items()); NP = n * n; S = len(A)
    if T in dict(A): return []
    top = [0]
    def nv(): top[0] += 1; return top[0]
    cl = []
    val = {}                                      # (wire, point) -> var, wires: gates 0..k-1
    for g in range(k):
        for p in range(NP): val[g, p] = nv()
    sel = {}                                      # (gate, side, source) -> var; sources: ("a", i) atom, ("g", h) gate h < g
    opv = [nv() for _ in range(k)]                # true = ∩
    for g in range(k):
        srcs = [("a", i) for i in range(S)] + [("g", h) for h in range(g)]
        for side in (0, 1):
            vs = [sel.setdefault((g, side, s), nv()) for s in srcs]
            cl.append(vs)                         # at least one
            cl += [[-x, -y] for x, y in itertools.combinations(vs, 2)]   # at most one
        for p in range(NP):
            ins = []
            for side in (0, 1):                   # x_side <-> OR_s (sel ∧ value of s at p)
                x = nv(); ins.append(x)
                for s in srcs:
                    sv = sel[g, side, s]
                    if s[0] == "a":
                        bit = A[s[1]][0] >> p & 1
                        cl.append([-sv, x] if bit else [-sv, -x])
                    else:
                        w = val[s[1], p]; cl += [[-sv, -w, x], [-sv, w, -x]]
            a, b, o, v = ins[0], ins[1], opv[g], val[g, p]
            cl += [[-o, -v, a], [-o, -v, b], [-o, v, -a, -b], [o, v, -a], [o, v, -b], [o, -v, a, b]]
    for p in range(NP): cl.append([val[k - 1, p] if T >> p & 1 else -val[k - 1, p]])
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve(): return None
        m = set(x for x in s.get_model() if x > 0)
    prog = []
    for g in range(k):
        srcs = [("a", i) for i in range(S)] + [("g", h) for h in range(g)]
        pick = [next(s for s in srcs if sel[g, side, s] in m) for side in (0, 1)]
        prog.append(("∩" if opv[g] in m else "∪", [A[s[1]][1] if s[0] == "a" else ("g", s[1]) for s in pick]))
    return prog

def evaluate(prog, n):
    A = atoms(n); inv = {v: k for k, v in A.items()}; w = []
    for op, (x, y) in prog:
        vx = w[x[1]] if x[0] == "g" else inv[x]; vy = w[y[1]] if y[0] == "g" else inv[y]
        w.append(vx & vy if op == "∩" else vx | vy)
    return w[-1]

def least(T, n, kmax):
    for k in range(1, kmax + 1):
        r = solve(T, n, k); print("k=%d %s" % (k, "UNSAT" if r is None else "SAT"), flush=True)
        if r is not None: assert evaluate(r, n) == T; return k, r
    return None, None

def demo():
    n = 3   # brute force on 3x3: every set reachable with <= 2 gates, compared with SAT
    A = list(atoms(n)); reach = {t: 0 for t in A}
    for _ in range(2):
        new = {}
        for x, y in itertools.product(list(reach), repeat=2):
            for z in (x & y, x | y):
                if z not in reach: new[z] = max(reach[x], reach[y]) + 1
        reach.update(new)
    import random; random.seed(3)
    for T in random.sample(sorted(reach), 25):
        k, _ = least(T, n, 3) if reach[T] else (0, [])
        assert k is not None and k <= reach[T] + 1, (T, k, reach[T])
    print("sideprog demo ok")

if __name__ == "__main__":
    a = sys.argv[1:]
    if "--demo" in a: demo(); sys.exit(0)
    T, n, kmax = int(a[0]), int(a[1]) if len(a) > 1 else 5, int(a[2]) if len(a) > 2 else 12
    T = sum(1 << p for p in range(n * n) if T >> p & 1)
    k, prog = least(T, n, kmax)
    print("least", k)
    for i, g in enumerate(prog or []): print(" g%d = %s %s" % (i, g[0], g[1]))
