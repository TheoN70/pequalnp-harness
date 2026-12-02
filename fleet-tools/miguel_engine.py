#!/usr/bin/env python3
"""miguel_engine.py: Python port of the kernel checks of MiguelTorresPerez's six-input value engine (merged
V_meta_127618__k12, open-goat/pequalnp-proofs#141911, and V_meta_127682__k13, #141853; Apache-2.0), and a parser of
his files. The engine proves "no free-NOT (signed) circuit of K gates" by a level-by-level live-wire search: a state is
a sorted list of live words (64-bit truth tables, normalised to bit 0 = 0), LevelN T k Ws = every state of Ws is
impossible within k steps; levelStep_fast replays every move of every state of level k+1 (pair a < b, op, keep a / b)
in a fixed order and each child that survives the free tests (too many live wires, or the sampled pairs mts x xts not
all separated) consumes one hint: a cut (a lower bound on a restriction of T, from a sub-function's own LowN), a KW
tightness test (monotone only) or (symmetry, state of level k). lowSearch: the input words are a state of the top
level -> LowN (K+1). tooSmall_two_not: a 4-point alternating chain forces 2 NOT gates -> value >= K + 3.

usage: python3 -I miguel_engine.py --replay <file.lean>     (replays every level of every sub-function; exit 1 on a failure)
"""
import itertools, re, sys

FULL = 2 ** 64 - 1
XN = [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
HIM = [2459565876494606882, 868082074056920076, 67555025218437360, 280375465148160, 4294901760]
LOM = [4919131752989213764, 3472328296227680304, 1080880403494997760, 71776119077928960, 281470681743360]
KEM = [11068046444225730969, 14106333703424951235, 17298308644996116495, 18374687579166474495, 18446462598732906495]
SHM = [1, 2, 4, 8, 16]

def xN(i): return XN[min(i, 5)]
def tb(w, p): return (w >> p) & 1 == 1
def nb(o, a, b): return a & b if o == 0 else a | b if o == 1 else a ^ (a & b) if o == 2 else b ^ (a & b)
def swapN(i, v): j = min(i, 4); return (v & KEM[j]) | ((v & HIM[j]) << SHM[j]) | ((v & LOM[j]) >> SHM[j])
def permN(l, v):
    for i in l: v = swapN(i, v)
    return v
def get16(cs, i): return cs[i] if i < len(cs) else None   # cs kept flat: toC16 / get16 is a 16-block index of the same list
def kidRaw(rest, a, b, z, ka, kb): return [z] + ([a] if ka else []) + ([b] if kb else []) + rest
def asc(s): return all(x < y for x, y in zip(s, s[1:])) and (not s or s[-1] < 2 ** 64)
def mkRep(N, m):
    r = 0
    for _ in range(m): r = 1 + r * 2 ** N
    return r
def packU(blkM, pow2N, w, PM):
    r = 0
    for m in reversed(PM): r = (blkM if w & m else 0) | r * pow2N
    return r
def packVraw(w, QM):
    r = 0
    for m in reversed(QM): r = (1 if w & m else 0) | r * 2
    return r
def mkWI(u, blkM, pow2N, repM, allM, PM, QM, w):
    uw = packU(blkM, pow2N, w, PM); vw = packVraw(w, QM) * repM; vw2 = vw if u else allM - vw
    return (w, uw, vw2, uw ^ vw2 if u else uw & vw2)

def avD(u, d, P, m): dm = d ^ m; return any(x == m or (u and x == dm) for x in P)
def cutRest(u, d, P, vs):
    acc = 0
    for v in vs:
        m = v & d
        if m == 0 or m == d: acc += 1
        elif not avD(u, d, P, m): return None
    return acc
def cutEval(u, k, rest, a, b, z, ka, kb, c):
    d, L, g, P = c
    s0 = cutRest(u, d, P, rest)
    if s0 is None: return False
    ma = a & d; ca = ma == 0 or ma == d
    if ka and not (ca or avD(u, d, P, ma)): return False
    mb = b & d; cb = mb == 0 or mb == d
    if kb and not (cb or avD(u, d, P, mb)): return False
    mz = z & d; cz = mz == 0 or mz == d
    sm = s0 + cz + (ka and ca) + (kb and cb)
    if cz or avD(u, d, P, mz): return k + g < L + sm
    return (ca or avD(u, d, P, ma)) and (cb or avD(u, d, P, mb)) and k + g + 1 < L + sm

def mkPool(u, P, gates):
    P = list(P)
    for o, i, j in gates:
        if u or o < 2: P.append(nb(o, P[i] if i < len(P) else 0, P[j] if j < len(P) else 0))
    return P
def mkCut(u, Z, c):
    s = Z[c[0]] if c[0] < len(Z) else (0, 0, [], False)
    return (s[0], s[1], len(c[1]), mkPool(u, [xN(v) & s[0] for v in s[2]], c[1]))

class Cfg:
    def __init__(s, u, T, t_cuts, kws, perms, mts, xts):
        s.u, s.T, s.cuts, s.kws, s.perms = u, T, t_cuts, kws, perms
        s.n0 = len(t_cuts); s.n1 = s.n0 + len(kws); s.M, s.N = len(mts), len(xts)
        s.pow2N = 2 ** s.N; s.blkM = s.pow2N - 1; s.repM = mkRep(s.N, s.M); s.allM = 2 ** (s.M * s.N) - 1
        s.PM = [2 ** p for p in mts]; s.QM = [2 ** n for n in xts]

def hintOK(C, k, nl, nx, rest, a, b, z, ka, kb, i):
    if i < C.n0: return cutEval(C.u, k, rest, a, b, z, ka, kb, C.cuts[i])
    if i < C.n1: raise NotImplementedError("KW hints (monotone u = false) not ported")
    d = i - C.n1
    if nl == 0 or d // nl >= len(C.perms) or d % nl >= len(nx): return False
    l, st = C.perms[d // nl], nx[d % nl]
    kd = kidRaw(rest, a, b, z, ka, kb)
    return len(kd) == len(st) and all((permN(l, w) if l else w) in st for w in kd)

class Out(Exception): pass

def branches(C, k, s):
    """every branch of state s in the checker's order: (rest, a, b, z, ka, kb, needs_hint)"""
    wi = [mkWI(C.u, C.blkM, C.pow2N, C.repM, C.allM, C.PM, C.QM, w) for w in s]
    suf = [0] * (len(wi) + 1)
    for i in range(len(wi) - 1, -1, -1): suf[i] = wi[i][3] | suf[i + 1]
    rlen = len(s) - 2; prefK = 0; prefA = []
    for ia, (a, ua, va, kaM) in enumerate(wi):
        pref = list(prefA); pk = prefK
        for ib in range(ia + 1, len(wi)):
            b, ub, vb, kbM = wi[ib]
            kRest = pk | suf[ib + 1]; bsWs = s[ib + 1:]
            if C.u:
                ops = [(a & b, (ua & ub) ^ (va & vb)), (a | b, (ua | ub) ^ (va | vb)),
                       (a ^ (a & b), (ua - (ua & ub)) ^ (va - (va & vb))), (b ^ (a & b), (ub - (ub & ua)) ^ (vb - (vb & va)))]
            else:
                ops = [(a & b, (ua & ub) & (va | vb)), (a | b, (ua | ub) & (va & vb))]
            for z, kz in ops:
                if z == 0 or z == FULL or z in s: continue
                m0 = kRest | kz
                for ka, kb, m in ((True, True, m0 | kaM | kbM), (True, False, m0 | kaM), (False, True, m0 | kbM), (False, False, m0)):
                    free = k < rlen + ka + kb or m != C.allM
                    yield pref + bsWs, a, b, z, ka, kb, not free
            pref = [b] + pref; pk |= kbM
        prefA = [a] + prefA; prefK |= kaM

def levelLoop(C, k, nl, nx, Ws, hs):
    hs = list(hs); p = 0
    for s in Ws:
        if not (asc(s) and C.T not in s): return False
        for rest, a, b, z, ka, kb, need in branches(C, k, s):
            if not need: continue
            if p >= len(hs) or not hintOK(C, k, nl, nx, rest, a, b, z, ka, kb, hs[p]): return False
            p += 1
    return True

# --- decHints: palette + nibble stream ---
def unpack16(ws):
    out = []
    for w in ws:
        for _ in range(15): out.append(w % 16); w //= 16
        out.append(w)
    return out
def decHints(pal, tokens, ws):
    flat = [x for blk in pal for x in blk]; g = lambda i: flat[i] if i < len(flat) else 0
    bs = unpack16(ws); acc = []; prev = 0; n = tokens; i = 0
    while n > 0 and i < len(bs):
        b = bs[i]; i += 1; n -= 1
        if b < 11: prev = g(b); acc.append(prev)
        elif b < 14: prev = g(11 + 16 * (b - 11) + bs[i]); i += 1; acc.append(prev)
        elif b == 14:
            r = bs[i]; i += 1
            if r == 15: acc += [prev] * (17 + bs[i] + 16 * bs[i + 1]); i += 2
            else: acc += [prev] * (r + 2)
        else:
            a = bs[i]; i += 1
            if a < 13: prev = g(59 + 16 * a + bs[i]); i += 1
            elif a == 13: prev = bs[i + 2] + 16 * (bs[i + 1] + 16 * bs[i]); i += 3
            elif a == 14: prev = bs[i + 3] + 16 * (bs[i + 2] + 16 * (bs[i + 1] + 16 * bs[i])); i += 4
            else:
                v = 0
                for j in range(6): v = v * 16 + bs[i + j]
                prev = v; i += 6
            acc.append(prev)
    return acc

# --- parser of his files ---
def parse(path):
    src = open(path, encoding="utf-8").read()
    W = {m[1]: int(m[2]) for m in re.finditer(r"^def (w\d+) : Nat := (\d+)$", src, re.M)}
    lst = lambda t: [W[x] if x in W else int(x) for x in re.findall(r"w\d+|\d+", t)]
    def ofl(t):
        m = re.match(r"\(ofL \[([\d,]+)\]\)", t)
        if not m: return int(t)
        v = 0
        for x in reversed([int(y) for y in m[1].split(",")]): v = x + v * 2 ** 60
        return v
    subs = {}
    for m in re.finditer(r"^def (\w+)_T : Nat := (\d+)$", src, re.M):
        n = m[1]; g = lambda key, n=n: re.search(r"^def %s_%s : [^=]*:= (.*)$" % (n, key), src, re.M)[1]
        R = [int(x) for x in re.findall(r"\d+", g("R"))]
        Z = [(int(a), int(b), [int(x) for x in re.findall(r"\d+", c)], f == "true")
             for a, b, c, f in re.findall(r"\((\d+),(\d+),\[([\d,]*)\],(true|false)\)", g("Z"))]
        C = [(int(a), [tuple(int(y) for y in t) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", b)])
             for a, b in re.findall(r"\((\d+),\[((?:\(\d+,\d+,\d+\),?)*)\]\)", g("C"))]
        tt = re.search(r"\(%s_C\.map \(mkCut true %s_Z\),(\[.*?\]),(\[.*\]),(\[[\d,]*\]),(\[[\d,]*\])\)$" % (n, n), g("t"))
        perms = [[int(x) for x in re.findall(r"\d+", p)] for p in re.findall(r"\[([\d,]*)\]", tt[2][1:-1])] if tt[2] != "[]" else []
        mts, xts = [int(x) for x in re.findall(r"\d+", tt[3])], [int(x) for x in re.findall(r"\d+", tt[4])]
        Pal = [[int(x) for x in re.findall(r"\d+", p)] for p in re.findall(r"\[([\d,]*)\]", g("P")[1:-1])]
        parts = {}   # (k, j) -> states; a level may be cut into parts d_k_j, each checked by its own levelStep_fast
        for lm in re.finditer(r"^def %s_d_(\d+)(?:_(\d+))? : List \(List Nat\) := (\[.*)$" % n, src, re.M):
            parts[(int(lm[1]), int(lm[2]) if lm[2] else -1)] = [lst(x) for x in re.findall(r"\[([w\d,]*)\]", lm[3][1:-1])]
        full = {}
        for (k, j) in sorted(parts): full.setdefault(k, []).extend(parts[(k, j)]) if j >= 0 or k not in full else None
        levels = []
        for th in re.finditer(r"^theorem %s_l_(\d+)(?:_(\d+))? : LevelN true %s_T \d+ %s_d_\d+(?:_\d+)? := levelStep_fast \(nl := (\d+)\) \(nx := (\[\]|%s_x_(\d+))\) \(decHints %s_P (\d+) \[([\d,]*)\]\)"
                              % (n, n, n, n, n), src, re.M):
            k, j = int(th[1]), int(th[2]) if th[2] else -1
            levels.append(dict(k=k, part=j, states=parts[(k, j)], nl=int(th[3]), nxk=int(th[5]) if th[5] else None, tokens=int(th[6]),
                               ws=[int(x) for x in th[7].split(",")] if th[7] else []))
        subs[n] = dict(T=int(m[2]), R=R, Z=Z, C=C, perms=perms, mts=mts, xts=xts, P=Pal, levels=levels, full=full)
    return subs, src

def replay(path):
    subs, _ = parse(path); bad = 0; nst = nh = 0
    for n, d in subs.items():
        C = Cfg(True, d["T"], [mkCut(True, d["Z"], c) for c in d["C"]], [], d["perms"], d["mts"], d["xts"])
        for L in d["levels"]:
            nx = d["full"][L["nxk"]] if L["nxk"] is not None else []
            assert L["nl"] == len(nx), (n, L["k"])
            hs = decHints(d["P"], L["tokens"], L["ws"])
            ok = levelLoop(C, L["k"] - 1, L["nl"], nx, L["states"], hs)   # levelStep_fast: LevelN (k-1) next -> LevelN k
            nst += len(L["states"]); nh += len(hs)
            if not ok: bad += 1; print("FAIL", n, "level", L["k"])
        if d["full"] and [xN(i) for i in d["R"]] not in d["full"][max(d["full"])]: print("root state missing", n); bad += 1
    print("%s: %d sub-functions, %d levels, %d states, %d hints, %d failures" % (path.split("/")[-1], len(subs), sum(len(d["levels"]) for d in subs.values()), nst, nh, bad))
    return bad == 0

# --- encoder (palette = Counter.most_common()[:267], runs only when shorter: checked on both merged files) ---
PAL_MAX = 11 + 48 + 13 * 16
def palette(hints):
    import collections
    flat = [v for v, _ in collections.Counter(hints).most_common()][:PAL_MAX]
    return [flat[i:i + 16] for i in range(0, len(flat), 16)]
def encHints(pal, hs):
    idx = {}
    for i, v in enumerate(x for b in pal for x in b): idx.setdefault(v, i)
    nib = []; tok = 0; i = 0
    while i < len(hs):
        v = hs[i]; p = idx.get(v); n0 = len(nib)
        if p is not None and p < 11: nib += [p]
        elif p is not None and p < 59: nib += [11 + (p - 11) // 16, (p - 11) % 16]
        elif p is not None: nib += [15, (p - 59) // 16, (p - 59) % 16]
        elif v < 4096: nib += [15, 13, v >> 8, (v >> 4) & 15, v & 15]
        elif v < 65536: nib += [15, 14, v >> 12, (v >> 8) & 15, (v >> 4) & 15, v & 15]
        else: assert v < 2 ** 24; nib += [15, 15] + [(v >> (4 * (5 - t))) & 15 for t in range(6)]
        c = len(nib) - n0; tok += 1; i += 1; j = i
        while j < len(hs) and hs[j] == v: j += 1
        r = j - i
        while r >= 2 and r * c > 2:
            q = min(r, 272); nib += [14, q - 2] if q <= 16 else [14, 15, (q - 17) % 16, (q - 17) // 16]; tok += 1; i += q; r -= q
    return tok, [sum(x << (4 * t) for t, x in enumerate(nib[a:a + 16])) for a in range(0, len(nib), 16)]

# --- full parse (data + layout) and render: his data section, text for text ---
def parse_full(path):
    src = open(path, encoding="utf-8").read(); subs, _ = parse(path)
    out = []
    for n, d in subs.items():
        g = lambda key: re.search(r"^def %s_%s : [^=]*:= (.*)$" % (n, key), src, re.M)[1]
        E = [tuple(int(x) for x in t) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", g("E"))]
        sl = []
        for m in re.finditer(r"^theorem %s_s_(\d+) : SliceProp true %s_R %s_T \((\d+),(\d+),\[([\d,]*)\],(true|false)\) := (mkSlice \(w := (\d+)\)|mkEqSlice \(src := (\d+)\) \(dst := (\d+)\)) %s_B (\w+)_B \w+_L" % (n, n, n, n), src, re.M):
            sl.append(dict(d=int(m[2]), L=int(m[3]), vs=[int(x) for x in re.findall(r"\d+", m[4])], flip=m[5] == "true",
                           w=int(m[7]) if m[7] else None, src=int(m[8]) if m[8] else None, dst=int(m[9]) if m[9] else None, G=m[10]))
        lev = {}
        for L in d["levels"]:
            lev.setdefault(L["k"], []).append(dict(states=L["states"], hints=decHints(d["P"], L["tokens"], L["ws"])))
        out.append(dict(name=n, T=d["T"], R=d["R"], E=E, slices=sl, C=d["C"], perms=d["perms"], mts=d["mts"], xts=d["xts"], levels=lev))
    tail = src[src.index("\ndef T_raw "):]
    m = re.search(r"tooSmall_two_not \(T := T_raw\) \(Tp := stop_T\) \(V := (\d+)\) \(p0 := (\d+)\) \(p1 := (\d+)\) \(p2 := (\d+)\) \(p3 := (\d+)\)", tail)
    wit = re.search(r"^def wit : Circuit := ⟨\[(.*)\], (\d+)⟩$", tail, re.M)
    gates = [(op, [int(x) for x in a.split(", ")]) for op, a in re.findall(r"⟨\.(and|or|not), \[([\d, ]+)\]⟩", wit[1])]
    top = dict(T=int(re.search(r"^def T_raw : Nat := (\d+)$", tail, re.M)[1]), V=int(m[1]), p=[int(m[i]) for i in range(2, 6)], gates=gates, out=int(wit[2]),
               sid=re.search(r"^namespace PEqualNP\.Outside\.(\S+)$", src, re.M)[1])
    return out, top, src[:src.index("def w0 : Nat := ")]

def ofl_txt(v):
    if v < 2 ** 64: return str(v)
    l = []
    while v: l.append(v % 2 ** 60); v //= 2 ** 60
    return "(ofL [%s])" % ",".join(map(str, l))

def tree(xs, op):   # balanced binary tree, left half = floor(n / 2), as his LevelN_append / ++ trees
    if len(xs) == 1: return xs[0]
    h = len(xs) // 2
    return "(%s)" % op(tree(xs[:h], op), tree(xs[h:], op))

def render(engine, subs, top, cut_z=8, cut_c=32, cut_parts=8, rfl_max=61, short=False):
    HB, RD16, RD32 = "set_option maxHeartbeats 0 in\n", "set_option maxRecDepth 16384 in\n", "set_option maxRecDepth 32768 in\n"
    wn = {}
    if short:   # w + base-62 digits, skipping any identifier the engine text uses (shorter state lists: ~30 KB on a 4,000-state trace)
        used = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", engine)) | {"wit", "with", "where", "while", "wait"}; D = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
        def nm(i):
            t = ""
            while True:
                t = D[i % 62] + t; i //= 62
                if not i: return "w" + t
        gen = (n for n in (nm(i) for i in itertools.count()) if n not in used)
    for sb in subs:
        for k in sorted(sb["levels"]):
            for pt in sb["levels"][k]:
                for st in pt["states"]:
                    for w in st:
                        if w not in wn: wn[w] = next(gen) if short else "w%d" % len(wn)
    o = [engine] + ["def %s : Nat := %d\n" % (v, w) for w, v in wn.items()] + ["\n"]
    sw = lambda st: "[%s]" % ",".join(wn[w] for w in st)
    for sb in subs:
        n = sb["name"]; L = lambda x: "[%s]" % ",".join(map(str, x))
        tup = lambda s: "(%d,%d,%s,%s)" % (s["d"], s["L"], L(s["vs"]), "true" if s["flip"] else "false")
        o.append("def %s_T : Nat := %d\ndef %s_R : List Nat := %s\n" % (n, sb["T"], n, L(sb["R"])))
        o.append("def %s_E : List (Nat × Nat × Nat) := [%s]\n" % (n, ",".join("(%d,%d,%d)" % e for e in sb["E"])))
        o.append(HB + "theorem %s_B : baseOK %s_T %s_R %s_E = true := by decide +kernel\n" % (n, n, n, n))
        for i, s in enumerate(sb["slices"]):
            how = "mkSlice (w := %d)" % s["w"] if s["src"] is None else "mkEqSlice (src := %d) (dst := %d)" % (s["src"], s["dst"])
            o.append(HB + "theorem %s_s_%d : SliceProp true %s_R %s_T %s := %s %s_B %s_B %s_L (by decide +kernel)\n" % (n, i, n, n, tup(s), how, n, s["G"], s["G"]))
        o.append("def %s_Z : List SliceD := [%s]\n" % (n, ",".join(map(tup, sb["slices"]))))
        if sb["slices"]:
            o.append((RD16 if len(sb["slices"]) >= cut_z else "") + "theorem %s_Z_ok : ∀ s ∈ %s_Z, SliceProp true %s_R %s_T s := by\n  intro s hs\n  unfold %s_Z at hs\n" % (n, n, n, n, n)
                     + "".join("  rcases List.mem_cons.mp hs with rfl | hs\n  · exact %s_s_%d\n" % (n, i) for i in range(len(sb["slices"]))) + "  exact absurd hs (by simp)\n")
        else: o.append("theorem %s_Z_ok : ∀ s ∈ %s_Z, SliceProp true %s_R %s_T s := fun _ h => by cases h\n" % (n, n, n, n))
        big = len(sb["C"]) >= cut_c
        o.append((RD16 if big else "") + "def %s_C : List (Nat × List (Nat × Nat × Nat)) := [%s]\n" % (n, ",".join("(%d,[%s])" % (a, ",".join("(%d,%d,%d)" % g for g in gs)) for a, gs in sb["C"])))
        o.append("def %s_t : Tabs := (%s_C.map (mkCut true %s_Z),[],[%s],%s,%s)\n" % (n, n, n, ",".join(map(L, sb["perms"])), L(sb["mts"]), L(sb["xts"])))
        o.append((RD16 if big else "") + HB + "theorem %s_tp : TabsP true %s_R %s_T %s_t := mkTabsP (cutsGood %s_Z_ok (by decide%s)) (by decide +kernel)\n"
                 % (n, n, n, n, n, " +kernel" if sb["slices"] else ""))
        M_, N_ = len(sb["mts"]), len(sb["xts"]); n0 = len(sb["C"])
        o.append("def %s_PM : List Nat := %s\ndef %s_QM : List Nat := %s\n" % (n, L([2 ** p for p in sb["mts"]]), n, L([2 ** q for q in sb["xts"]])))
        o.append("def %s_C16 := toC16 %s_t.cuts\ndef %s_K16 := toC16 (%s_t.kws.map mkKwM)\n" % (n, n, n, n))
        o.append(RD16 + HB + "theorem %s_cfg : DagCfg true %s_R %s_T %s_E %s_t %d %d %d %d %d %d %s %s %s_PM %s_QM %s_C16 %s_K16 := mkDagCfg %s_B %s_tp (by decide +kernel)\n"
                 % (n, n, n, n, n, n0, n0, 2 ** N_ - 1, M_, N_, 2 ** N_, ofl_txt(mkRep(N_, M_)), ofl_txt(2 ** (M_ * N_) - 1), n, n, n, n, n, n))
        allh = [h for k in sorted(sb["levels"]) for pt in sb["levels"][k] for h in pt["hints"]]
        pal = palette(allh)
        o.append("def %s_P : List (List Nat) := [%s]\n" % (n, ",".join(map(L, pal))))
        ks = sorted(sb["levels"]); prev = None
        for k in ks:
            parts = sb["levels"][k]
            for j, pt in enumerate(parts):
                tag = "%d_%d" % (k, j) if len(parts) > 1 else "%d" % k
                tok, ws = encHints(pal, pt["hints"])
                o.append("def %s_d_%s : List (List Nat) := [%s]\n" % (n, tag, ",".join(sw(st) for st in pt["states"])))
                if prev is None:
                    o.append(RD32 + HB + "theorem %s_l_%s : LevelN true %s_T %d %s_d_%s := levelStep_fast (nl := 0) (nx := []) (decHints %s_P %d %s) %s_cfg (LevelN_nil true %s_T %d) rfl rfl (by decide +kernel)\n"
                             % (n, tag, n, k, n, tag, n, tok, L(ws), n, n, k - 1))
                else:
                    o.append(RD32 + HB + "theorem %s_l_%s : LevelN true %s_T %d %s_d_%s := levelStep_fast (nl := %d) (nx := %s_x_%d) (decHints %s_P %d %s) %s_cfg %s_l_%d %s_n_%d rfl (by decide +kernel)\n"
                             % (n, tag, n, k, n, tag, prev[1], n, prev[0], n, tok, L(ws), n, n, prev[0], n, prev[0]))
            if len(parts) > 1:
                rd = RD16 if len(parts) >= cut_parts else ""
                o.append(rd + "def %s_d_%d : List (List Nat) := %s\n" % (n, k, tree(["%s_d_%d_%d" % (n, k, j) for j in range(len(parts))], lambda a, b: "%s ++ %s" % (a, b))))
                o.append(rd + "theorem %s_l_%d : LevelN true %s_T %d %s_d_%d := %s\n" % (n, k, n, k, n, k, tree(["%s_l_%d_%d" % (n, k, j) for j in range(len(parts))], lambda a, b: "LevelN_append %s %s" % (a, b))))
            if k != ks[-1]:
                cnt = sum(len(pt["states"]) for pt in parts)
                o.append("def %s_x_%d := toC16 %s_d_%d\n" % (n, k, n, k))
                o.append((RD16 + HB + "theorem %s_n_%d : %d = %s_d_%d.length := by decide +kernel\n" if cnt > rfl_max else "theorem %s_n_%d : %d = %s_d_%d.length := rfl\n") % (n, k, cnt, n, k))
                prev = (k, cnt)
        o.append(RD16 + HB + "theorem %s_L : LowN true %s_R %s_T %d := lowSearch %s_B %s_l_%d (by decide +kernel)\n\n" % (n, n, n, ks[-1] + 1, n, n, ks[-1]))
    t = top; sid = t["sid"]; fn = "(fun x : Fin 6 → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))" % t["T"]
    g = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in t["gates"])
    o.append("def T_raw : Nat := %d\ndef wit : Circuit := ⟨[%s], %d⟩\n" % (t["T"], g, t["out"]))
    o.append("theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]\n")
    o.append(HB + "theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)\n")
    o.append("theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) %d := ⟨wit, wit_legal, by decide, wit_ok⟩\n" % t["V"])
    o.append("theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : %d ≤ t := by\n" % t["V"])
    if len(t["p"]) == 4:
        o.append("  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := %d) (p0 := %d) (p1 := %d) (p2 := %d) (p3 := %d) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T %d; exact stop_L) h hlt\n\n"
                 % (t["V"], *t["p"], t["V"] - 2))
    else:   # foudress's engine (#143195): one NOT from a 2-point chain, free-NOT bound V - 1
        o.append("  by_contra! hlt; exact tooSmall_one_not (T := T_raw) (Tp := stop_T) (V := %d) (p0 := %d) (p1 := %d) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T %d; exact stop_L) h hlt\n\n"
                 % (t["V"], *t["p"], t["V"] - 1))
    o.append("end PEqualNP.Outside.%s\n\n" % sid)
    o.append("theorem PEqualNP.Outside.%s : PEqualNP.MetaComplexity.HasCircuitSize 6 %s %d ∧\n  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 %s t → %d ≤ t :=\n  ⟨PEqualNP.Outside.%s.upper, PEqualNP.Outside.%s.lower⟩\n" % (sid, fn, t["V"], fn, t["V"], sid, sid))
    return "".join(o)

def demo():
    import os
    here = os.path.dirname(os.path.realpath(__file__))
    for f in ("value6nm_miguel_141911.lean", "value6nm_miguel_141853.lean"):
        path = os.path.join(here, "templates", f); src = open(path, encoding="utf-8").read()
        assert replay(path), f
        subs, top, engine = parse_full(path); out = render(engine, subs, top)
        if out != src:
            a, b = src.split("\n"), out.split("\n"); i = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
            print("DIFF %s line %d\n his: %s\n ours: %s" % (f, i + 1, a[i][:300] if i < len(a) else "<eof>", b[i][:300] if i < len(b) else "<eof>")); sys.exit(1)
    print("miguel_engine demo ok")

if __name__ == "__main__":
    if sys.argv[1] == "--replay": sys.exit(0 if all([replay(p) for p in sys.argv[2:]]) else 1)
    if sys.argv[1] == "--demo": demo()
