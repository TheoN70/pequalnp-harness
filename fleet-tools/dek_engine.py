#!/usr/bin/env python3
"""dek_engine.py: Python port of the in-kernel search of Dekelsb's Table 2 M >= 14 files (merged L_meta_48533 and 146 others):
the `core` section (st, sp, cov, twice, hit, hits, flag, flag2, rect, join, bip, anyE, fhit, clq3-6, rmF, star, flk, mkX, rm,
ins, child, put, kids, mid, f0-f2, pair, scan, pairs*, fr, fs, nots, node, frz, max0, midO, nodeO, prd, cv, tst) and the
BinarySearch `nots` / `mv` / `look` / `look1` the bs*leaf* theorems call. `Bool.rec e t c` = `t if c else e`; Nat.sub truncates.
A faithful translation, so a leaf `bsKplainAfB k t z [wires] = false` must evaluate False here as in Lean.

usage: python3 -I dek_engine.py <merged.lean> [leaf names ...]   evaluates the file's bs*leaf* theorems (all if none named)
"""
import re, sys, time
sys.setrecursionlimit(100000)

class W:
    __slots__ = ("s", "a", "b", "c", "r")
    def __init__(self, s, a, b, c, r): self.s, self.a, self.b, self.c, self.r = s, a, b, c, r
class X:
    __slots__ = ("w", "s", "q", "u")
    def __init__(self, w, s, q, u): self.w, self.s, self.q, self.u = w, s, q, u

def sub(a, b): return a - b if a > b else 0

class Engine:
    def __init__(self, NN, AA, HX, HY):
        self.NN, self.AA, self.HX, self.HY = NN, AA, HX, HY

    # ---- core ----
    def sp(self, d, l, s): return (s ^ ((s >> self.NN) & l)) & (l if d else (s & l))
    def cov(self, d, l, v):
        r = 0
        for w in v: r |= self.sp(d, l, w.s)
        return r
    def twice(self, d, l, v):
        r = 0; tail = 0
        for w in reversed(v):          # (sp w & cov tail) | twice tail
            r |= self.sp(d, l, w.s) & tail; tail |= self.sp(d, l, w.s)
        return r
    def hit(self, f, e): return (f & e & self.HX) != 0 and (f & e & self.HY) != 0
    def hits(self, f, m): return any(self.hit(f, e) for e in m)
    def flag(self, d, l, o, w): return (self.sp(d, l, w.s) & o) + self.AA
    def flag2(self, d, l, o, w):
        if not d: return self.flag(False, l, o, w)
        return self.flag(True, l, o, w) if (self.sp(False, l, w.s) & o) == 0 else self.flag(False, l, o, w)
    def rect(self, d, l, o, v, m=()):
        m = list(m)
        for w in v:
            f = self.flag(d, l, o, w)
            if self.hits(f, m): return True
            m = [f] + m
        return False
    def join(self, k, f, cs, S, O, R):
        if not cs: return k([(S, O)] + R)
        (ca, cb), rest = cs[0], cs[1:]
        ha, hb = self.hits(f, ca), self.hits(f, cb)
        if ha: return True if hb else self.join(k, f, rest, cb + S, ca + O, R)
        return self.join(k, f, rest, ca + S, cb + O, R) if hb else self.join(k, f, rest, S, O, [(ca, cb)] + R)
    def bip(self, d, l, o, v, cs):
        if not v: return False
        f = self.flag2(d, l, o, v[0])
        return self.join(lambda cs2: self.bip(d, l, o, v[1:], cs2), f, cs, [f], [], [])
    def anyE(self, m):
        for i, f in enumerate(m):
            if self.hits(f, m[i + 1:]): return True
        return False
    def fhit(self, f, m): return [e for e in m if self.hit(f, e)]
    def clq(self, k, m):           # clq3 .. clq6
        for i, f in enumerate(m):
            sub_ = self.fhit(f, m[i + 1:])
            if (self.anyE(sub_) if k == 3 else self.clq(k - 1, sub_)): return True
        return False
    def rmF(self, f, m):            # drops only the first element hitting f
        for i, e in enumerate(m):
            if self.hit(f, e): return m[:i] + m[i + 1:]
        return list(m)
    def star(self, m):
        for i, f in enumerate(m):
            t = m[i + 1:]
            if self.hits(f, t):
                if not self.anyE(t): return True
                r = self.rmF(f, t)
                return False if self.hits(f, r) else (not self.anyE(r))
        return True
    def flk(self, d, l, o, v, k): return k([self.flag2(d, l, o, w) for w in v])
    def mkX(self, d, l, o, v): return [X(w, w.s, w.s >> self.NN, self.sp(d, l, w.s) & o) for w in v]
    @staticmethod
    def rm(x, y, v, h): return h([w for w in v if w.s != x and w.s != y])
    @staticmethod
    def ins(o, v, h):               # v sorted by decreasing s; equal s -> False
        for i, w in enumerate(v):
            if w.s <= o.s:
                return False if w.s == o.s else h(v[:i] + [o] + v[i:])
        return h(v + [o])
    @staticmethod
    def child(f, g, mk, z): return mk(f(z)) if (z & g) == g else False
    def put(self, m, s, x, y, v, h):
        if s == 0 or s == m: return False
        return self.ins(W(s, x, y, x | y, 0), v, h)
    def kids(self, c, e, n, z, x, y, a, c2, oa, oc, mk):
        if oa and oc and c(lambda h: mk(lambda r: self.rm(a, c2, r, h)), z): return True
        if n + 1 <= e and ((oc and c(lambda h: mk(lambda r: self.rm(c2, c2, r, h)), sub(z, x))) or
                           (oa and c(lambda h: mk(lambda r: self.rm(a, a, r, h)), sub(z, y)))): return True
        return n + 2 <= e and c(mk, sub(sub(z, x), y))
    def mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y):
        zz = sub(z + (a.c & c.c), x | y)
        if (zz & g) != g: return False
        return self.kids(lambda mk, zq: self.child(f, g, mk, zq), e, n, zz, a.c, c.c, a.s, c.s, da == 0, dc == 0,
                         lambda h: self.put(m, s, x, y, v, h))
    @staticmethod
    def pair(h, A, C):
        a, s, q, u = A.w, A.s, A.q, A.u; c, s2, q2, u2 = C.w, C.s, C.q, C.u
        if h(a, c, (u & s2) ^ u, (u2 & s) ^ u2, s & s2, a.a | c.a, a.b & c.b): return True
        return h(a, c, u & q2, u2 & q, s | s2, a.a & c.a, a.b | c.b)
    @staticmethod
    def pairs(h, xs): return any(h(xs[i], xs[j]) for i in range(len(xs)) for j in range(i + 1, len(xs)))
    @staticmethod
    def pairsP(q, h, xs): return any(a.s == q and any(c.s != q and h(a, c) for c in xs) for a in xs)
    @staticmethod
    def pairsQ(q, q2, h, xs): return any(a.s == q and any(c.s == q2 and h(a, c) for c in xs) for a in xs)
    @staticmethod
    def fr(xs): return [a for a in xs if a.w.r == 0]
    @staticmethod
    def fs(xs): return [a for a in xs if a.w.r != 0]
    def pairsN(self, h, xs):
        r = self.fr(xs)
        return self.pairs(h, r) or any(h(a, c) for a in r for c in self.fs(xs))
    def pairsS(self, h, xs): return self.pairs(h, self.fs(xs))
    def wst(self, d, l, v): return l ^ self.twice(d, l, v)
    def _node(self, midf, d, l, e, n, v, go):
        xs = self.mkX(d, l, self.wst(d, l, v), v)
        if n <= e: g = (lambda *a: midf(*a)) if n + 1 <= e else (lambda a, c, da, dc, s, x, y: da * dc == 0 and midf(a, c, da, dc, s, x, y))
        else: g = lambda a, c, da, dc, s, x, y: (da | dc) == 0 and midf(a, c, da, dc, s, x, y)
        return go(lambda A, C: self.pair(g, A, C), xs)
    def node(self, f, d, l, m, gg, e, n, z, v, go):
        return self._node(lambda a, c, da, dc, s, x, y: self.mid(f, m, gg, e, sub(n, 1), z, v, a, c, da, dc, s, x, y), d, l, e, n, v, go)
    def nodeO(self, thr, f, d, l, m, gg, e, n, z, v, go):
        return self._node(lambda a, c, da, dc, s, x, y: s > thr and self.mid(f, m, gg, e, sub(n, 1), z, v, a, c, da, dc, s, x, y), d, l, e, n, v, go)
    @staticmethod
    def frz(v): return [W(w.s, w.a, w.b, w.c, 3) for w in v]
    @staticmethod
    def max0(v):
        r = 0
        for w in reversed(v):
            if w.r == 0: r = r if w.s <= r else w.s
        return r
    def cv(self, d, l, v, b): return b if d else (b if self.cov(d, l, v) == l else False)
    def tst(self, d, l, e, v, F):
        n = len(v); o = lambda: self.wst(d, l, v)
        if n == e: return False if self.rect(d, l, o(), v) else F(0)
        if n + 1 == e:
            if self.bip(d, l, o(), v, []): return False
            return F(0) if self.flk(d, l, o(), v, self.star) else F(1)
        for j, k in ((2, 4), (3, 5), (4, 6)):
            if n + j == e: return False if self.flk(d, l, o(), v, lambda m: self.clq(k, m)) else F(0)
        return F(0)
    # ---- BinarySearch nots / mv / look / look1 ----
    def nots(self, f, m, g, e, n, z, q, v, r):
        for a in r:
            if a.s + 1 == q: continue
            s = a.s ^ m
            def body(v2, a=a, s=s):
                if n <= e and self.child(lambda zz: (lambda vv: f(s, zz, vv)), g, lambda h: self.rm(a.s, a.s, v2, h), z): return True
                return n + 1 <= e and self.child(lambda zz: (lambda vv: f(s, zz, vv)), g, lambda h: h(v2), sub(z, a.c))
            if self.ins(W(s, a.b, a.a, a.c, 0), v, body): return True
        return False
    def mv(self, F, l, m, g, k, t, z, v, y):
        n = len(v)
        if self.node(lambda zz: (lambda vv: F(sub(k, 1), t, zz, vv)), t > 0, l, m, g, sub(sub(k, t), y), n, z, v, self.pairsN): return True
        if t == 0: return False
        s = t - 1; v1 = v if s > 0 else self.frz(v)
        def fq(q, zq, vq):
            def inner(yy):
                if self.node(lambda zz: (lambda vv: F(sub(k, 2), s, zz, vv)), s > 0, l, m, g, sub(sub(sub(k, 1), s), yy), len(vq), zq, vq,
                             lambda h, xs: self.pairsP(q, h, xs)): return True
                if s == 0: return False
                s2 = s - 1
                def fq2(q2, z2, v2):
                    return self.cv(s2 > 0, l, v2, self.tst(s2 > 0, l, sub(sub(k, 1), s2), v2, lambda y2:
                        self.node(lambda zz: (lambda vv: F(sub(k, 3), s2, zz, vv)), s2 > 0, l, m, g, sub(sub(sub(k, 2), s2), y2), len(v2), z2, v2,
                                  lambda h, xs: self.pairsQ(q, q2, h, xs))))
                return self.nots(fq2, m, g, sub(sub(sub(k, 1), s2), yy), len(vq), zq, q + 1, vq, vq)
            return self.cv(s > 0, l, vq, self.tst(s > 0, l, sub(k, s), vq, inner))
        return self.nots(fq, m, g, sub(sub(k, s), y), n, z, 0, v1, v1)
    def look(self, l, m, g, fuel):
        def run(k, t, z, v):
            if fuel == 0 or len(v) <= 1: return True
            return self.tst(t > 0, l, sub(k + 1, t), v, lambda y: self.mv(self.look(l, m, g, fuel - 1), l, m, g, k, t, z, v, y))
        return run
    def look1(self, l, m, g, K, fuel):
        def run(k, t, z, v):
            if fuel == 0 or len(v) <= 1: return True
            ih = self.look1(l, m, g, K, fuel - 1)
            return self.tst(t > 0, l, sub(k + 1, t), v, lambda y:
                self.nodeO(self.max0(v), lambda zz: (lambda vv: ih(sub(k, 1), t, zz, vv)), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v, self.pairsS)
                or self.mv(self.look(l, m, g, K), l, m, g, k, t, z, v, y))
        return run

# ---- reading a merged file ----
def hexnum(x): return int(x, 0)

def load(path):
    src = open(path, encoding="utf-8").read()
    gv = lambda n: hexnum(re.search(r"^def %s : (?:Nat|ℕ) := (0x[0-9a-f]+|\d+)$" % n, src, re.M).group(1))
    NN, AA, HX, HY = gv("NN"), gv("AA"), gv("HX"), gv("HY")
    raw = [hexnum(x) for x in re.findall(r"0x[0-9a-f]+", re.search(r"^def rawP : List ℕ := (\[.*\])$", src, re.M).group(1))]
    groups = sorted(((int(k), [hexnum(x) for x in re.findall(r"0x[0-9a-f]+", body)]) for k, body in re.findall(r"^def kmGroup(\d+) : Array Nat := #\[(.*)\]$", src, re.M)))
    flat = [v for _, g in groups for v in g]
    a, md = map(int, re.search(r"^def kz \(Z : Nat\) : Nat := let h := \(Z % 64 \+ (\d+)\*\(Z / 64\)\) % (\d+);", src, re.M).groups())
    kz = lambda Z: (flat[(Z % 64 + a * (Z // 64)) % md] if (Z % 64 + a * (Z // 64)) % md < len(flat) else 0)
    FULL, FPM = (1 << NN) - 1, (1 << 64) - 1
    lz = lambda Z: AA & (kz(Z) ^ FULL); fz = lambda Z: FPM & (kz(Z) ^ FULL)
    mz = lambda Z: lz(Z) | fz(Z) | (lz(Z) << NN)
    E = Engine(NN, AA, HX, HY)
    # csig: hex literal or `(rawP.getD i 0 &&& mz 0) op (rawP.getD j 0 &&& mz 0)` or `X op csigK`
    env = {}
    def ev(expr):
        expr = expr.strip()
        if re.fullmatch(r"0x[0-9a-f]+", expr): return int(expr, 16)
        if re.fullmatch(r"csig\d+", expr): return env[expr]
        if expr == "mz 0": return mz(0)
        if expr == "lz 0": return lz(0)
        m = re.fullmatch(r"\(rawP\.getD (\d+) 0 &&& mz 0\)", expr)
        if m: return raw[int(m.group(1))] & mz(0)
        depth = 0
        for i, ch in enumerate(expr):
            depth += ch == "("; depth -= ch == ")"
            if depth == 0 and expr[i:i + 5] in (" &&& ", " ||| ", " ^^^ "):
                l, r = ev(expr[:i]), ev(expr[i + 5:]); op = expr[i:i + 5]
                return l & r if op == " &&& " else l | r if op == " ||| " else l ^ r
        if expr.startswith("(") and expr.endswith(")"): return ev(expr[1:-1])
        raise ValueError(expr)
    for name, body in re.findall(r"^def (csig\d+) : ℕ := (.*)$", src, re.M): env[name] = ev(body)
    wires = {}
    for name, body in re.findall(r"^def (cwire\d+) : W := ⟨(.*)⟩$", src, re.M):
        parts, depth, cur = [], 0, ""
        for ch in body:
            if ch == "," and depth == 0: parts.append(cur); cur = ""; continue
            depth += ch == "("; depth -= ch == ")"; cur += ch
        parts.append(cur)
        wires[name] = W(*[ev(p) for p in parts])
    # table1 = cut3 entries (Z != 0) as (Z, L) (gradedRow 1 keeps L); rootGuard = pL (16 for each)
    cut3 = []
    for lev in (3, 2, 1):
        for name in sorted(set(re.findall(r"^def (face%dpart\d+) : " % lev, src, re.M)), key=lambda s: int(s.split("part")[1])):
            cut3 += [(int(z), int(l)) for z, l in re.findall(r"\((\d+),(\d+)\)", re.search(r"^def %s : List \(ℕ × ℕ\) := (.*)$" % name, src, re.M).group(1))]
    def pL(L):
        r = 0
        for d in reversed(L): r = (r << 5) + d
        return r
    return dict(src=src, E=E, lz=lz, mz=mz, wires=wires, cut3=cut3, pL=pL, raw=raw, MM=int(re.search(r"^def MM : ℕ := (\d+)$", src, re.M).group(1)))

def leaves(D):
    out = []
    for name, runner, k, t, z, ws in re.findall(r"^theorem (bs\d+leaf\d+) : (bs\d+(?:plain|first)\d+f\d+) (\d+) (\d+) \((0x[0-9a-f]+)\) \[([^\]]*)\] = false", D["src"], re.M):
        out.append((name, runner, int(k), int(t), int(z, 16), [w.strip() for w in ws.split(",")]))
    return out

def runner(D, name, table):
    m = re.fullmatch(r"bs(\d+)(plain|first)(\d+)f(\d+)", name)
    g = D["pL"]([16] * len(table))
    E, l, mm = D["E"], D["lz"](0), D["mz"](0)
    K, f = int(m.group(3)), int(m.group(4))
    return E.look(l, mm, g, K) if m.group(2) == "plain" else E.look1(l, mm, g, K, f)

if __name__ == "__main__":
    D = load(sys.argv[1]); want = set(sys.argv[2:])
    table1 = [e for e in D["cut3"] if e[0] != 0]
    for name, rn, k, t, z, ws in leaves(D):
        if want and name not in want: continue
        if not rn.startswith("bs1"): continue   # grade 1 only: table1 (grades 2, 3 use other tables)
        t0 = time.time(); r = runner(D, rn, table1)(k, t, z, [D["wires"][w] for w in ws])
        print("%s %s %d %d -> %s (%.1fs)" % (name, rn, k, t, r, time.time() - t0), flush=True)

# ---- the root check `BinarySearch.chk E Q Z K t H ph` (the gcheck lemmas) ----
def pL(L):
    r = 0
    for d in reversed(L): r = (r << 5) + d
    return r

def mkW(P, s):
    a = pL([1 if (s & n) == 0 else 0 for n in P]); b = pL([1 if (s & n) == n else 0 for n in P])
    return W(s, a, b, a | b, 3)

def addS(o, v):                     # sorted by decreasing s, no duplicate s
    for i, w in enumerate(v):
        if w.s <= o.s: return v if o.s == w.s else v[:i] + [o] + v[i:]
    return v + [o]

def avl(P, m, L):
    r = []
    for w in reversed(L):
        x = w & m
        if x != 0 and x != m: r = addS(mkW(P, x), r)
    return r

class Root:
    def __init__(self, D, MM):
        self.D, self.E, self.MM = D, D["E"], MM
    def hb(self, H, x): return (H >> (x % self.MM)) & 1 == 1
    def pairsC(self, H, h, xs):
        return any(self.hb(H, xs[i].s + xs[j].s) and h(xs[i], xs[j]) for i in range(len(xs)) for j in range(i + 1, len(xs)))
    def anySub(self, d, l, v, c, h):
        E = self.E
        if not v: return h([])
        w, t = v[0], v[1:]
        if self.anySub(d, l, t, c | E.sp(d, l, w.s), lambda r: h([w] + r)): return True
        return (c | E.cov(d, l, t)) == l and self.anySub(d, l, t, c, h)
    def topC(self, l, m, g, K, H, ph, k, t, z, v, runner_wrap=None):
        E = self.E
        if len(v) <= 1: return True
        look1 = E.look1(l, m, g, K, K); look = E.look(l, m, g, K)
        if runner_wrap: look1, look = runner_wrap("first", look1), runner_wrap("plain", look)
        def inner(y):
            if E.node(lambda zz: (lambda vv: look1(sub(k, 1), t, zz, vv)), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v,
                      lambda h, xs: self.pairsC(H, h, E.fs(xs))): return True
            return ph == 1 and E.mv(look, l, m, g, k, t, z, v, y)
        return E.tst(t > 0, l, sub(k + 1, t), v, inner)
    def chk(self, Q, Z, K, t, H, ph, runner_wrap=None, glob=False):
        """BinarySearch.chk (budget 16 + (K - t - L)); glob=True: the global chk of okS / the floor (budget 16 + (K - L))"""
        D, E = self.D, self.E
        l, m = D["lz"](Z), D["mz"](Z); P = [D["mz"](e[0]) for e in Q]
        g = pL([16] * len(Q)); B = pL([16 + (sub(K, e[1]) if glob else sub(sub(K, t), e[1])) for e in Q]); p = 0   # E = []: pwr = 0
        v = avl(P, m, D["raw"])
        def startv(r):
            if not (p == 0 or any(w.s == p for w in r)): return False
            if len(r) > sub(K + 1, t): return False
            return E.child(lambda zz: (lambda rr: self.topC(l, m, g, K, H, ph, K, t, zz, rr, runner_wrap)), g, lambda h: h(r), sub(B, sum(w.c for w in r)))
        return self.anySub(t > 0, l, v, 0, startv)
