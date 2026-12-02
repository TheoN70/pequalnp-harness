#!/usr/bin/env python3
"""miguel_gen.py: a six-input value file (non-monotone, k = free-NOT size + 2) on MiguelTorresPerez's engine (merged
#141911 / #141853, Apache-2.0, templates/value6nm_miguel_141853.lean; checks ported in miguel_engine.py), with our own
search: the top proves "no free-NOT circuit of k-3 gates" for the plain table by levels of impossible states (greedy: first
cut that closes a branch, else the child up to symmetry becomes a state of the level below, as his own traces are built);
cuts are made on demand from restrictions of the function (inputs fixed), each carrying the exact free-NOT size of the
restriction (live mode 1), proved recursively the same way; tooSmall_two_not adds the 2 NOT gates (4-point chain).

usage: python3 -I miguel_gen.py --table T --id L-meta-N <out.lean> [--witness live_mode2_output.txt] [--k K]
"""
import itertools, os, re, subprocess, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import miguel_engine as M

FULL = 2 ** 64 - 1
# engine: foudress's merged V_meta_128282__k13 (open-goat/pequalnp-proofs#143195): MiguelTorresPerez's engine (#141853) plus
# tooSmall_one_not / tooSmall_direct / tooSmall_split_mono; MG_TPL=miguel for Miguel's own file
TPL, TID, TCITE = (os.path.join(HERE, "templates", "value6nm_miguel_141853.lean"), "V_meta_127682__k13", "V_meta_127682__k13 by MiguelTorresPerez (open-goat/pequalnp-proofs#141853, Apache-2.0)") \
    if os.environ.get("MG_TPL", "miguel") == "miguel" else (os.path.join(HERE, "templates", "value6nm_combined.lean"), "V_meta_128282__k13",
    "V_meta_128282__k13 by foudress (open-goat/pequalnp-proofs#143195, Apache-2.0: MiguelTorresPerez's engine with one-NOT / direct tops), "
    "with the equality-slice block (rowEq .. mkEqSlice) of V_meta_127682__k13 by MiguelTorresPerez (#141853, Apache-2.0)")
MAXSTATES = int(os.environ.get("MG_MAXSTATES", "20000"))
SUBMAX = int(os.environ.get("MG_SUBMAX", "20000"))   # a sub-function proof over this many states: its bound is lowered instead (cheaper proof, weaker cut)
ROWS = [int(x) for x in os.environ["MG_ROWS"].split(",")] if os.environ.get("MG_ROWS") else None
REUSE = os.environ.get("MG_REUSE", "0") == "1"; GFIRST = os.environ.get("MG_GFIRST", "1") == "1"
NEED = int(os.environ.get("MG_NEED", "3")); DEPTH = int(os.environ.get("MG_DEPTH", "2"))

def bit(T, r): return (T >> r) & 1
def plain(T): return T ^ FULL if T & 1 else T
def support(T): return [i for i in range(6) if any(bit(T, r) != bit(T, r ^ (1 << i)) for r in range(64))]
def rowOf(vs, w, r):
    for v in vs:
        if r & 1: w |= 1 << v
        r >>= 1
    return w

_live = {}
def fsize(G, hi=12):
    """exact free-NOT (signed) size: live mode 1"""
    if G in _live: return _live[G]
    if G in (0, FULL): return 0
    vm = sum(1 << i for i in support(G))   # live starts from the inputs of its mask: an unused input would cost gates
    if bin(vm).count("1") == 1: _live[G] = 0; return 0
    o = subprocess.run([os.path.join(HERE, "live"), "%016x" % G, hex(vm), "1", "0", "1", str(hi), "24"], capture_output=True, text=True, timeout=900).stdout
    m = re.search(r"^N=(\d+) FOUND", o, re.M); _live[G] = int(m[1]) if m else None
    return _live[G]

def restriction(F, R, fixed):
    """fixed: {input: bit}. Returns (G, vs, w, d, flip) with G on inputs 0..m-1 (its support), or None when constant."""
    w = sum(b << i for i, b in fixed.items())
    rest = [i for i in R if i not in fixed]
    d = sum(1 << q for q in range(64) if all(bit(q, i) == b for i, b in fixed.items()))
    flip = bit(F, w)
    G0 = sum(((bit(F, rowOf(rest, w, r)) ^ flip) << r) for r in range(64))
    if G0 == 0: return None
    sup = support(G0)
    vs = [rest[j] for j in sup]; w2 = w   # inputs of rest the restriction ignores: fixed to 0 (already 0 in w)
    d2 = sum(1 << q for q in range(64) if all(bit(q, i) == bit(w2, i) for i in R if i not in vs) and q & ~sum(1 << i for i in R) == 0) | 0
    d2 = sum(1 << q for q in range(64) if all(bit(q, i) == bit(w2, i) for i in range(6) if i not in vs))
    G = sum(((bit(F, rowOf(vs, w2, r)) ^ flip) << r) for r in range(64))
    return G, vs, w2, d2, flip == 1

def essential(G, R):
    E = []
    for i in R:
        r = next(r for r in range(64) if not bit(r, i) and bit(G, r) != bit(G, r | 1 << i))
        E.append((i, r, r | 1 << i))
    return E

def symmetries(G, m):
    out = [[]]
    for p in itertools.permutations(range(m)):
        if list(p) == list(range(m)): continue
        seq, cur = [], list(range(m))   # bubble sort: adjacent swaps taking identity to p
        for i in range(m):
            j = cur.index(p[i])
            for t in range(j - 1, i - 1, -1): cur[t], cur[t + 1] = cur[t + 1], cur[t]; seq.append(t)
        if M.permN(seq, G) == G: out.append(seq)
    return out

_canon = {}
def canonical(G, m):
    """least table over input permutations p of 0..m-1, with p: G_p[r] = G[r'] where bit j of r' = bit p[j] of r"""
    if (G, m) in _canon: return _canon[(G, m)]
    best = None
    for p in itertools.permutations(range(m)):
        Gp = 0
        for r in range(2 ** m):
            r2 = sum(((r >> p[j]) & 1) << j for j in range(m))
            Gp |= bit(G, r2) << r
        Gp = sum(bit(Gp, r % (2 ** m)) << r for r in range(64))
        if best is None or Gp < best[0]: best = (Gp, p)
    _canon[(G, m)] = best
    return best

def recanon(c):
    """re-express a slice on its sub-function's canonical form: same restriction, inputs reordered"""
    m = len(c["vs"]); Gp, p = canonical(c["G"], m)
    inv = [p.index(i) for i in range(m)]
    c["vs"] = [c["vs"][inv[i]] for i in range(m)]; c["G"] = Gp
    return c

class Fn:
    """one function to prove: plain table G (bit 0 = 0) whose support is 0..m-1 (sub-function) or R (top)."""
    def __init__(s, G, R):
        s.G, s.R = G, R; s.m = len(R)
        rows = range(2 ** max(R) * 2) if R == list(range(len(R))) else range(64)
        s.mts = [r for r in rows if bit(G, r)]; s.xts = [r for r in rows if not bit(G, r)]
        if ROWS:   # MG_ROWS=M,N (foudress samples ~12 x 9): M true and N false rows, evenly spread (smaller pair masks, a weaker free test)
            pick = lambda xs, n: xs if len(xs) <= n else [xs[(i * len(xs)) // n] for i in range(n)]
            s.mts, s.xts = pick(s.mts, ROWS[0]), pick(s.xts, ROWS[1])

class Gen:
    def __init__(s, log=False): s.done = {}; s.order = []; s.log = log; s.best = {}
    def say(s, *a):
        if s.log: print(*a, file=sys.stderr, flush=True)

    def candidates(s, F):
        """slices of F: 1 or 2 inputs fixed, with their exact free-NOT size"""
        out = []
        for nfix in range(1, int(os.environ.get("MG_NFIX", "3")) + 1):
            for ins in itertools.combinations(F.R, nfix):
                for bits in itertools.product((0, 1), repeat=nfix):
                    r = restriction(F.G, F.R, dict(zip(ins, bits)))
                    if r is None: continue
                    G, vs, w, d, flip = r
                    if not vs: continue
                    L = fsize(G)
                    if L and L >= 2: out.append(dict(G=G, vs=vs, w=w, d=d, flip=flip, L=L))
        if os.environ.get("MG_EQ", "1") == "1":   # x_dst := x_src (mkEqSlice), the identified function must read every remaining input
            for src in F.R:
                for dst in F.R:
                    if src == dst: continue
                    vs = [i for i in F.R if i != dst]
                    rowEq = lambda r: (lambda q: q | (1 << dst) if bit(q, src) else q)(rowOf(vs, 0, r))
                    flip = bit(F.G, rowEq(0))
                    G = sum(((bit(F.G, rowEq(r)) ^ flip) << r) for r in range(64))
                    if G == 0 or support(G) != list(range(len(vs))): continue
                    d = sum(1 << q for q in range(64) if bit(q, src) == bit(q, dst) and all(not bit(q, i) for i in range(6) if i not in F.R))
                    L = fsize(G)
                    if L and L >= 2: out.append(dict(G=G, vs=vs, w=None, src=src, dst=dst, d=d, flip=flip == 1, L=L))
        out = [recanon(c) for c in out]
        out.sort(key=lambda c: -c["L"])
        return out

    def prove(s, G, R, L):
        """LowN L for plain G with roots R; returns the sub-function's name"""
        key = (G, tuple(R), L)
        if key in s.done: return s.done[key]
        F = Fn(G, R); cands = s.candidates(F)
        u = True; C = M.Cfg(u, G, [], [], symmetries(G, len(R)) if R == list(range(len(R))) else [[]], F.mts, F.xts)
        Z, Cl = [], []   # slices used (index into Z) and cut entries (slice index, gates)
        def try_new_cut(k, rest, a, b, z, ka, kb):
            key = (lambda c: ((c["G"], len(c["vs"])) not in s.best, -c.get("Lp", c["L"]))) if REUSE else (lambda c: (-c.get("Lp", c["L"]), (c["G"], len(c["vs"])) not in s.best))
            best = None   # MG_GFIRST=1: the closing cut with the fewest prebuilt gates (a gate-free cut closes many later branches), then the highest bound
            for c in sorted(cands, key=key):   # proved sub-functions first at equal bound (MG_REUSE=1: first at any bound)
                if "Lp" not in c:   # the bound a cut carries is the one its sub-function proves (exact size first, then lower)
                    c["Lp"], c["name"] = s.provable(c["G"], len(c["vs"]), c["L"])
                if not c["Lp"]: continue
                d = c["d"]; P0 = [M.xN(v) & d for v in c["vs"]]
                words = rest + ([a] if ka else []) + ([b] if kb else [])
                need = []
                for v in words:
                    mm = v & d
                    if mm == 0 or mm == d or M.avD(u, d, P0, mm): continue
                    need.append(mm)
                need = list(dict.fromkeys(need))
                if len(need) > NEED: continue
                gates, P = [], list(P0)
                for t in need:
                    if M.avD(u, d, P, t): continue
                    g = next(((o, i, j) for o in range(4) for i in range(len(P)) for j in range(len(P)) if i != j and M.nb(o, P[i], P[j]) in (t, d ^ t)), None)
                    if g is not None: gates.append(g); P.append(M.nb(g[0], P[g[1]], P[g[2]])); continue
                    if DEPTH < 2: break
                    two = None   # two gates: an intermediate y = op(P[i], P[j]), then op(y, P[h]) = t
                    for o1 in range(4):
                        for i in range(len(P)):
                            for j in range(len(P)):
                                if i == j: continue
                                y = M.nb(o1, P[i], P[j])
                                if y in (0, d) or y in P: continue
                                h = next(((o2, hh) for o2 in range(4) for hh in range(len(P)) if M.nb(o2, y, P[hh]) in (t, d ^ t) or M.nb(o2, P[hh], y) in (t, d ^ t)), None)
                                if h: two = (o1, i, j, h); break
                            if two: break
                        if two: break
                    if two is None: break
                    o1, i, j, (o2, hh) = two; y = M.nb(o1, P[i], P[j]); P.append(y); gates.append((o1, i, j)); yi = len(P) - 1
                    gates.append((o2, yi, hh) if M.nb(o2, y, P[hh]) in (t, d ^ t) else (o2, hh, yi)); P.append(M.nb(gates[-1][0], P[gates[-1][1]], P[gates[-1][2]]))
                else:
                    cut = (d, c["Lp"], len(gates), P)
                    if M.cutEval(u, k, rest, a, b, z, ka, kb, cut):
                        if not GFIRST: return add(c, gates, cut)
                        if best is None or len(gates) < len(best[1]): best = (c, gates, cut)
                        if not gates: break
            return add(*best) if best else None
        def add(c, gates, cut):
            zi = next((i for i, x in enumerate(Z) if x is c), None)
            if zi is None: Z.append(c); zi = len(Z) - 1
            Cl.append((zi, gates)); C.cuts.append(cut); C.n0 += 1; C.n1 += 1
            return C.n0 - 1
        levels, hints = s.search(C, [M.xN(i) for i in R], L - 1, try_new_cut, MAXSTATES if len(R) == 6 else SUBMAX)
        if levels is None: raise RuntimeError("no trace for %x (R=%s, L=%d): %s" % (G, R, L, hints))
        sub = dict(T=G, R=list(R), E=essential(G, R), Zc=Z, C=Cl, perms=C.perms, mts=F.mts, xts=F.xts, levels=levels, hints=hints, L=L)
        name = "s%d" % len(s.order); sub["name"] = name; s.order.append(sub); s.done[key] = name
        s.say("proved %s: %d inputs, L=%d, %d slices, %d cuts, %d states" % (name, len(R), L, len(Z), len(Cl), sum(len(v) for v in levels.values())))
        return name

    def provable(s, G, m, L0):
        """largest L <= L0 that prove() reaches for G on inputs 0..m-1: (L, name), or (0, None)"""
        if (G, m) in s.best: return s.best[(G, m)]
        res = (0, None)
        for L in range(L0, 1, -1):
            try: res = (L, s.prove(G, list(range(m)), L)); break
            except RuntimeError: continue
        s.best[(G, m)] = res
        return res

    def search(s, C, root, K, new_cut, cap=None):
        """depth-first: a state is kept only once every branch is closed (cut, or a child state proved one level down)"""
        memo, dec = {}, {}   # (key, k) -> bool ; (key, k) -> [("c", i) | ("s", perm index, child key)]
        sys.setrecursionlimit(10000)
        cnt = [0]
        def canon(kd):
            best = None
            for pi, l in enumerate(C.perms):
                key = tuple(sorted(M.permN(l, w) for w in kd) if l else sorted(kd))
                if best is None or key < best[0]: best = (key, pi)
            return best
        def solve(key, k):
            if (key, k) in memo: return memo[(key, k)]
            memo[(key, k)] = False   # no cycles (k decreases) ; provisional
            hs = []
            for rest, a, b, z, ka, kb, need in M.branches(C, k - 1, list(key)):
                if not need: continue
                c = next((i for i, cut in enumerate(C.cuts) if M.cutEval(C.u, k - 1, rest, a, b, z, ka, kb, cut)), None)
                if c is None: c = new_cut(k - 1, rest, a, b, z, ka, kb)
                if c is not None: hs.append(("c", c)); continue
                kd = M.kidRaw(rest, a, b, z, ka, kb)
                if C.T in kd or k - 1 < 1: return False
                ck, pi = canon(kd)
                cnt[0] += 1
                if cnt[0] > (cap or MAXSTATES) * 20: raise RuntimeError("search too large")
                if not solve(ck, k - 1): return False
                hs.append(("s", pi, ck))
            memo[(key, k)] = True; dec[(key, k)] = hs
            return True
        rk = tuple(root)
        if not solve(rk, K): return None, "root not provable with these cuts"
        levels, index = {}, {}
        todo = [(rk, K)]; seen = {(rk, K)}
        while todo:   # breadth-first over the proof DAG: level lists in discovery order
            nxt = []
            for key, k in todo:
                index[(key, k)] = len(levels.setdefault(k, [])); levels[k].append(list(key))
                for h in dec[(key, k)]:
                    if h[0] == "s" and (h[2], k - 1) not in seen: seen.add((h[2], k - 1)); nxt.append((h[2], k - 1))
            todo = nxt
        if sum(len(v) for v in levels.values()) > (cap or MAXSTATES): return None, "over %d states" % (cap or MAXSTATES)
        hints = {}
        for k, sts in levels.items():
            nl = len(levels.get(k - 1, []))
            hints[k] = [[h[1] if h[0] == "c" else C.n1 + h[1] * nl + index[(h[2], k - 1)] for h in dec[(tuple(st), k)]] for st in sts]
        return levels, hints

def parts(states, hints, max_states=int(os.environ.get("MG_PART_STATES", "64")), max_hints=int(os.environ.get("MG_PART_HINTS", "1000"))):
    out, cur = [], dict(states=[], hints=[])
    for st, hs in zip(states, hints):
        if cur["states"] and (len(cur["states"]) >= max_states or len(cur["hints"]) + len(hs) > max_hints):
            out.append(cur); cur = dict(states=[], hints=[])
        cur["states"].append(st); cur["hints"] += hs
    out.append(cur)
    return out

def chain(T):
    """rows p0 ⊆ p1 ⊆ p2 ⊆ p3 with T = 1, 0, 1, 0 (nm2OK): 2 NOT gates needed"""
    for p0 in range(64):
        if not bit(T, p0): continue
        for p1 in range(64):
            if p1 & p0 != p0 or p1 == p0 or bit(T, p1): continue
            for p2 in range(64):
                if p2 & p1 != p1 or p2 == p1 or not bit(T, p2): continue
                for p3 in range(64):
                    if p3 & p2 == p2 and p3 != p2 and not bit(T, p3): return [p0, p1, p2, p3]
    return None

def lst_witness(T, G, seeds=8, secs=10):
    """a G-gate AND/OR/NOT circuit by fleet-tools/lst mode 1: (G, [(op, a, b)]) or (None, None)"""
    for seed in range(1, seeds + 1):
        o = subprocess.run([os.path.join(HERE, "lst"), "1", str(G), str(seed), str(secs), "6", "0", str(T)], capture_output=True, text=True, timeout=secs + 30).stdout
        if not o.startswith("FOUND"): continue
        gs = []
        for m in re.finditer(r"^w(\d+) = (AND|OR|NOT)\(w(\d+)(?:,w(\d+))?\)$", o, re.M):
            assert int(m[1]) == 6 + len(gs)
            x = int(m[3]); gs.append((m[2].lower(), x, int(m[4]) if m[4] else x))
        w = [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
        for op, x, y in gs: w.append(w[x] & w[y] if op == "and" else w[x] | w[y] if op == "or" else ~w[x] & FULL)
        if w[-1] == T and len(gs) == G: return G, gs
    return None, None

def chain2(T):
    """rows p0 ⊆ p1 with T = 1, 0 (nm1OK): at least one NOT gate"""
    for p0 in range(64):
        if bit(T, p0):
            for p1 in range(64):
                if p1 & p0 == p0 and p1 != p0 and not bit(T, p1): return [p0, p1]
    return None

def main(a):
    T = int(a[a.index("--table") + 1]); gid = a[a.index("--id") + 1]; out = a[-1]
    sys.path.insert(0, HERE); import value6nm_gen as V
    if "--witness" in a: os.environ["VALUE6NM_LIVE_OUT"] = a[a.index("--witness") + 1]
    Tp = plain(T); R = support(Tp); fs = fsize(Tp)
    if R != list(range(6)): print("table ignores an input: not this engine's top", file=sys.stderr); sys.exit(3)
    p = chain(T); d = 2   # 4-point chain: 2 NOT gates (tooSmall_two_not); else a 2-point chain and one NOT (tooSmall_one_not, foudress's engine)
    if p is None: p = chain2(T); d = 1
    if p is None or fs is None: print("monotone or free-NOT size unknown", file=sys.stderr); sys.exit(3)
    if d == 1 and os.environ.get("MG_TPL", "miguel") == "miguel": print("one-NOT top needs foudress's engine", file=sys.stderr); sys.exit(3)
    k, gates = lst_witness(T, fs + d) if "--witness" not in a else (None, None)
    if not gates: k, gates = V.live2(T, hi=int(os.environ.get("VALUE6NM_HI", "13")))
    if not gates: print("no witness", file=sys.stderr); sys.exit(2)
    if fs + d != k: print("k = %d, free-NOT size %s, %d NOT gates forced: k != free-NOT + %d" % (k, fs, d, d), file=sys.stderr); sys.exit(3)
    if k > int(os.environ.get("MG_KMAX", "13")): print("k = %d above MG_KMAX" % k, file=sys.stderr); sys.exit(3)
    g = Gen(log="--log" in a); top = Fn(Tp, R)
    g.prove(Tp, R, k - d)
    need, todo = set(), [g.order[-1]["name"]]; byname = {sb["name"]: sb for sb in g.order}
    while todo:
        n = todo.pop()
        if n in need: continue
        need.add(n); todo += [c["name"] for c in byname[n]["Zc"]]
    subs = []
    for sb in g.order:
        if sb["name"] not in need: continue
        lv = {}
        for kk in sorted(sb["levels"]): lv[kk] = parts(sb["levels"][kk], sb["hints"][kk])
        sl = [dict(d=c["d"], L=c["Lp"], vs=c["vs"], flip=c["flip"], w=c["w"], src=c.get("src"), dst=c.get("dst"), G=c["name"]) for c in sb["Zc"]]
        subs.append(dict(name=sb["name"], T=sb["T"], R=sb["R"], E=sb["E"], slices=sl, C=sb["C"], perms=sb["perms"], mts=sb["mts"], xts=sb["xts"], levels=lv))
    subs[-1]["name"] = "stop"
    for sb in subs:
        for sl in sb["slices"]:
            if sl["G"] == g.order[-1]["name"]: sl["G"] = "stop"
    sid = "V_%s__k%d" % (gid[2:].replace("-", "_"), k)
    engine = open(TPL, encoding="utf-8").read(); engine = engine[:engine.index("def w0 : Nat := ")].replace(TID, sid)
    hdr = ("-- Engine copied verbatim from the merged %s;\n" % TCITE +
           "-- the search trace (levels, cuts, sub-functions) is generated for this table by fleet-tools/miguel_gen.py.\n")
    engine = engine.replace("import PEqualNP.Defs\n", "import PEqualNP.Defs\n" + hdr, 1)
    gs = [(op, [x] if op == "not" else [x, y]) for op, x, y in gates]
    src = M.render(engine, subs, dict(T=T, V=k, p=p, gates=gs, out=6 + len(gates) - 1, sid=sid), short=os.environ.get("MG_SHORT", "1") == "1")
    open(out, "w", encoding="utf-8").write(src)
    print("k=%d module=PEqualNP.Outside.%s subs=%d states=%d bytes=%d" % (k, sid, len(subs), sum(len(pt["states"]) for sb in subs for v in sb["levels"].values() for pt in v), len(src.encode())))

if __name__ == "__main__":
    main(sys.argv[1:])
