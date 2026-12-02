#!/usr/bin/env python3
"""value6nm_gen.py: six-input value units on a NON-monotone table ("The six-input function with table T has an AND/OR/NOT
circuit of fan-in two with at most VALUE gates, and none smaller"), k = the exact signed size (fleet-tools/live mode 2).

Engine: templates/value6nm_76702.lean = the merged V_meta_76702__k10 (landed in open-goat/pequalnp-proofs e96e93c77b; ~80
merged siblings V_meta_70779..79270, k 7-12): the Sol engine of Dekelsb / willakone (12 cut masks, restrictions to 0 and to 1)
with a NOT bridge (bridge_not / ex_sol_not), so the lower bound holds for every AND/OR/NOT circuit. Data only per unit:
- the instance from a set P of (true point, false point) pairs: rows 0..63, then per true point its pairs and an "x" spacer,
  then per false point its pairs and a "y" spacer (sol_gen.instance's layout with P given: 76702 is rebuilt bit for bit from
  its own P); cut masks = sol13_gen.cut_masks with spacers never cut and "x_j := 1" dropping every row (as notsave_gen);
- P: every pair in increasing Hamming distance (ties by (t, f)), the first NPAIRS (Anton Eklund's rule, #138956 / #139295:
  first 400); any P is sound, more pairs = a stronger bound and a heavier check;
- f / EF: a least DNF of T (cubes_gen.least, mixed literals: a negated one is rawP.getD i 0 ^^^ mz 0);
- k and the witness: live mode 2 (exact, prints a least circuit); roots chk [] rt 0 (k-1) t for t < 4, root_hi [4..k-1].
- k >= VALUE6NM_RT_K (12): restriction bounds rt (kristopolous's merged V_meta_127107__k13, #141932: the same engine and
  instance, 400 Hamming pairs, plus rt1..rt3): Z = sol13_gen.zs (|Z| <= 3 cuts), L = exact signed size of the restriction
  - |Z| - 1 (willakone's sol13 rule; a live time-out takes the largest size of its one-cut-larger restrictions), rt filter
  0 <= e.2; entries the kernel rejects are lowered by sol_fit.py --gen value6nm_gen.py (--rt / --diag as sol_gen).
The 76702 family's own tables are all antitone; a binate table needs a pair set that makes every root check false.

usage: sat-venv/bin/python -I value6nm_gen.py <lease.json> <out.lean> [--pairs N]
       sat-venv/bin/python -I value6nm_gen.py --table T --id L-meta-N <out.lean> [--pairs N] [--k K]
       ... [--rt "Z:L,.."] [--diag] [--clone DIR (ignored)]   (sol_fit.py --gen value6nm_gen.py drives the rt fit)
       sat-venv/bin/python -I value6nm_gen.py --demo      (rebuilds V_meta_76702__k10 byte for byte from its own P and witness)
A table with a kept value6mig_cache.py file (master/leases/value6mig/<T>.lean, k = 13, MiguelTorresPerez's engine via miguel_gen.py):
that file, the placeholder id L-meta-1 replaced by the unit's (VALUE6MIG=0 to stop).
Exit 0 written, 2 no witness, 3 not this family (monotone table, other statement, k < VALUE6NM_KMIN 9), 4 k above VALUE6NM_KMAX.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value6nm_76702.lean"); TID, TT, TK = "V_meta_76702__k10", 30131879935, 10
TITLE = re.compile(r"^The six-input function with table (\d+) has an AND/OR/NOT circuit of fan-in two with at most")
NPAIRS = int(os.environ.get("VALUE6NM_PAIRS", "400")); KMAX = int(os.environ.get("VALUE6NM_KMAX", "11"))
KMIN = int(os.environ.get("VALUE6NM_KMIN", "9"))   # k <= 8: cole_gen / value6_gen give 28-40 KB files checked in 10-30 s

def mono(T): return all(not (T >> x & 1) or T >> (x | 1 << i) & 1 for x in range(64) for i in range(6))

def pairs(T, n=NPAIRS):
    ps = [(a, b) for a in range(64) if T >> a & 1 for b in range(64) if not T >> b & 1]
    return sorted(ps, key=lambda p: (bin(p[0] ^ p[1]).count("1"), p))[:n]

def instance(T, P):
    co = [(r, 0, "") for r in range(64)]
    for t in sorted({t for t, _ in P}): co += [(t, f, "A") for (u, f) in sorted(P) if u == t]; co.append((0, 0, "x"))
    for f in sorted({f for _, f in P}): co += [(t, f, "A") for (t, g) in sorted(P, key=lambda p: (p[1], p[0])) if g == f]; co.append((0, 0, "y"))
    NN = len(co); bits = lambda c: sum(1 << i for i, x in enumerate(co) if c(x))
    sp = lambda fl, st: list(zip([st] + [c for c, x in enumerate(co) if x[2] == fl][:-1], [c for c, x in enumerate(co) if x[2] == fl]))
    segX = sp("x", 63)
    return dict(NN=NN, AA=bits(lambda x: x[2] == "A"), HX=bits(lambda x: x[2] == "x"), HY=bits(lambda x: x[2] == "y"),
                TG=bits(lambda x: x[2] == "A") | sum(1 << r for r in range(64) if T >> r & 1),
                raw=[sum(((a >> i & 1) << c) | ((b >> i & 1) << (NN + c)) for c, (a, b, _) in enumerate(co)) for i in range(6)],
                segX=segX, segY=sp("y", segX[-1][1]))

def live2(T, hi=int(os.environ.get("VALUE6NM_HI", "12"))):
    """exact AND/OR/NOT size and a least circuit [(op, a, b)] (b = a for not) on wires 0..5 then 6.."""
    lo = os.environ.get("VALUE6NM_LIVE_OUT")   # a saved live mode 2 output for T (a k = 13 search takes 4-25 min on the box)
    o = open(lo).read() if lo else subprocess.run([os.path.join(HERE, "live"), "%016x" % T, "0x3f", "2", "0", "1", str(hi), "26"], capture_output=True,
                                                  text=True, timeout=int(os.environ.get("LIVE2_S", "300"))).stdout
    if lo and "target %016x " % T not in o: return None, None
    m = re.search(r"^N=(\d+) FOUND", o, re.M)
    if not m: return None, None
    wire = {(0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000)[i]: i for i in range(6)}
    gs = []
    for op, a, b, c in re.findall(r"^  (and|or|not) ([0-9a-f]{16}) ([0-9a-f]{16}) -> ([0-9a-f]{16})", o[m.end():], re.M):
        a, b, c = int(a, 16), int(b, 16), int(c, 16)
        gs.append((op, wire[a], wire[a] if op == "not" else wire[b])); wire.setdefault(c, 5 + len(gs))
    assert len(gs) == int(m.group(1)) and evalc(gs) == T, "live circuit does not decode"
    return int(m.group(1)), gs

def evalc(gs):
    w = [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
    for op, a, b in gs: w.append(w[a] & w[b] if op == "and" else w[a] | w[b] if op == "or" else ~w[a] & (2 ** 64 - 1))
    return w[-1]

def big(x):   # 76702's notation: Nat.lor (Nat.shiftLeft (<higher limbs>) 64) <low limb>
    limbs = []
    while True:
        limbs.append(x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    e = "0x%x" % limbs[-1]
    for l in reversed(limbs[:-1]): e = "Nat.lor (Nat.shiftLeft (%s) 64) 0x%x" % (e, l)
    return e

def rt_bounds(T):
    """{Z: L} restriction bounds: exact signed size (live mode 2, RT_LIVE_S each, RT_PAR at once) - |Z| - 1"""
    from sol13_gen import restr, zs
    from concurrent.futures import ThreadPoolExecutor
    def size(Z):
        try: o = subprocess.run([os.path.join(HERE, "live"), "%016x" % restr(T, Z), "0x3f", "2", "0", "1", "13", "23"], capture_output=True,
                                text=True, timeout=int(os.environ.get("RT_LIVE_S", "30"))).stdout
        except subprocess.TimeoutExpired: return None
        m = re.search(r"^N=(\d+) FOUND", o, re.M); return int(m.group(1)) if m else 0
    Zs = zs(T)
    with ThreadPoolExecutor(int(os.environ.get("RT_PAR", "6"))) as ex: S = dict(zip(Zs, ex.map(size, Zs)))
    for Z in sorted(Zs, key=lambda z: -bin(z).count("1")):   # time-out: a restriction of it is no bigger (sound, weaker)
        if S[Z] is None: S[Z] = max([S[Z | 1 << j] or 0 for j in range(12) if Z | 1 << j in S and Z | 1 << j != Z], default=0)
    return {Z: S[Z] - bin(Z).count("1") - 1 for Z in Zs if S[Z] - bin(Z).count("1") - 1 >= 1}

def build(gid, T, k, gates, P, stmt=None, dnf=None, rt=None, diag=False):
    from sol13_gen import cut_masks
    sid = "V_%s__k%d" % (gid[2:].replace("-", "_"), k)   # L-meta-N -> V_meta_N__kK (tools/pnp.sh value's file)
    I = instance(T, P); s = open(TPL, encoding="utf-8").read().replace(TID, sid)
    def sub(pat, new, cnt=1):
        nonlocal s
        assert len(re.findall(pat, s, re.M)) == cnt, (pat, len(re.findall(pat, s, re.M)))
        s = re.sub(pat, lambda _: new, s, flags=re.M)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 9: I["TG"], **{3 + i: I["raw"][i] for i in range(6)},
         **{10 + i: (c | (2 ** 64 - 1 if i >= 6 else 0)) & ~(I["HX"] | I["HY"]) for i, c in enumerate(cut_masks(I))}}
    for j, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % j, "def bigNat_%d : Nat := %s" % (j, big(v)))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    for n, key in (("segsX", "segX"), ("segsY", "segY")):
        sub(r"^def %s : List \(ℕ × ℕ\) := .*$" % n, "def %s : List (ℕ × ℕ) := [%s]" % (n, ", ".join("(%d, %d)" % e for e in I[key])))
    if dnf is None:
        from cubes_gen import least
        dnf = least(T)
    lit = lambda i, v: "x %d" % i if v == 1 else "!x %d" % i
    term = lambda c: (lambda xs: xs[0] if len(xs) == 1 else "(%s)" % " && ".join(xs))([lit(i, v) for i, v in enumerate(c) if v != 2])
    sub(r"^def f \(x : Fin 6 → Bool\) : Bool := .*$", "def f (x : Fin 6 → Bool) : Bool := " + " || ".join(term(c) for c in dnf))
    def lfold(xs, op):
        e = xs[0]
        for x in xs[1:]: e = "(%s %s %s)" % (e, op, x)
        return e
    elit = lambda i, v: "rawP.getD %d 0" % i if v == 1 else "(rawP.getD %d 0 ^^^ mz 0)" % i
    sub(r"^def EF : ℕ := .*$", "def EF : ℕ := " + lfold([lfold([elit(i, v) for i, v in enumerate(c) if v != 2], "&&&") for c in dnf], "|||"))
    sub(r"decide \(%d ≤ e\.2\)" % TK, "decide (%d ≤ e.2)" % (0 if rt else k))
    if rt:
        rl = lambda n: "[%s]" % ", ".join("(%d, %d)" % (Z, L) for Z, L in rt.items() if bin(Z).count("1") == n)
        for n in (1, 2, 3): sub(r"^def rt%d : List \(ℕ × ℕ\) := \[\]$" % n, "def rt%d : List (ℕ × ℕ) := %s" % (n, rl(n)))
        if diag:   # one kernel check per entry, named by its line (sol_fit.py lowers the rejected ones)
            prev = {3: "[]", 2: "rt3", 1: "(rt2 ++ rt3)"}
            for n in (3, 2, 1):
                ex = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nexample : okE [] (pr %s %d) (%d, %d) = true := by decide +kernel -- RT %d %d\n"
                             % (prev[n], Z, Z, L, Z, L) for Z, L in rt.items() if bin(Z).count("1") == n)
                a = re.search(r"^lemma i%d : .*$" % n, s, re.M).group(0); s = s.replace(a, a + "\n" + ex, 1)
    for t in range(4): sub(r"^theorem root_%d : chk \[\] rt 0 %d %d FF 1" % (t, TK - 1, t), "theorem root_%d : chk [] rt 0 %d %d FF 1" % (t, k - 1, t))
    hs = list(range(4, k))   # k >= 6
    sub(r"^theorem root_hi : okT \[\] rt 0 %d \[.*\]" % TK, "theorem root_hi : okT [] rt 0 %d [%s]" % (k, ", ".join(map(str, hs))))
    sub(r"^lemma iroot : Imp \[\] 0 %d " % TK, "lemma iroot : Imp [] 0 %d " % k)
    sub(r"^  obtain ⟨h4, .*⟩ := h$", "  obtain ⟨%s⟩ := h" % ", ".join("h%d" % i for i in hs))
    sub(r"^  · exact one h4\n(  · exact one h\d+\n)*  · exact one h\d+\)\n", "".join("  · exact one h%d\n" % i for i in hs)[:-1] + ")\n")
    sub(r"^  ⟨\[⟨\..*\], \d+⟩$", "  ⟨[%s], %d⟩" % (", ".join("⟨.%s, [%d]⟩" % (op, a) if op == "not" else "⟨.%s, [%d, %d]⟩" % (op, a, b)
                                                       for op, a, b in gates), 6 + len(gates) - 1))
    s = re.sub(r"\b%d\b" % TT, str(T), s)
    s = re.sub(r"(theorem lowerV \(t : ℕ\) \(h : HasCircuitSize 6 target t\) : |have hge : |theorem upperV : HasCircuitSize 6 target |"
               r"HasCircuitSize 6 target |HasCircuitSize 6 target t → )%d\b" % TK, lambda m: m.group(1) + str(k), s)
    s = re.sub(r"(\(PEqualNP\.MetaComplexity\.tableIndex x\)\) )%d( ∧|$)" % TK, lambda m: m.group(1) + str(k) + m.group(2), s, flags=re.M)
    s = re.sub(r"(t → )%d( ≤ t := by)$" % TK, lambda m: m.group(1) + str(k) + m.group(2), s, flags=re.M)
    G = int(os.environ.get("VALUE6NM_ROOT_PARTS", "0"))   # k >= 12: one theorem per root t, its chk cut over G covers of the MM row buckets (sol_gen's value split)
    if G:
        pre = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
        a0 = s.index(pre + "theorem root_0 :"); b0 = s.index("open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n", a0)
        MMv = int(re.search(r"^def MM : ℕ := (\d+)$", s, re.M).group(1)); c = -(-MMv // G)
        P = [(sum(1 << r for r in range(x, min(x + c, MMv))), 0) for x in range(0, MMv, c)] + [(0, 1)] if G > 1 else [(None, 1)]
        ps = ", ".join("((0x%x), %d)" % q for q in P) if G > 1 else ""
        roots = ""
        for t in range(k):
            n = "root_%d" % t
            if G == 1: roots += pre + "theorem %s : chk [] rt 0 %d %d FF 1 = false := by decide +kernel\n" % (n, k - 1, t); continue
            roots += "".join(pre + "theorem %sc%d : chk [] rt 0 %d %d (0x%x) %d = false := by decide +kernel\n" % (n, i, k - 1, t, h, ph) for i, (h, ph) in enumerate(P))
            roots += (pre + "theorem %sfull : mFull [%s] = true := by decide +kernel\n" % (n, ps)
                      + "lemma %s : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 %d %d p.1 p.2 = false := by\n" % (n, k - 1, t)
                      + "  refine ⟨[%s], %sfull, fun p hp => ?_⟩\n" % (ps, n)
                      + "  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n"
                      + "  rcases hp with " + " | ".join(["h"] * len(P)) + "\n" + "".join("  · subst h; exact %sc%d\n" % (n, i) for i in range(len(P))))
        use = "one root_%d" if G == 1 else "root_%d"
        roots += ("lemma iroot : Imp [] 0 %d := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n" % k
                  + "".join(("  · exact " + use + "\n") % t for t in range(k)) + "  )\n")
        s = s[:a0] + roots + s[b0:]
    if stmt is not None:
        h = "theorem PEqualNP.Outside.%s : " % sid; a = s.index(h) + len(h)
        s = s[:a] + stmt.strip() + s[s.index(" := by\n", a):]
    return s, sid

def main(a):
    npairs = NPAIRS; kk = None; given = {}; diag = "--diag" in a
    if diag: a.remove("--diag")
    if "--clone" in a: i = a.index("--clone"); del a[i:i + 2]
    if "--rt" in a: i = a.index("--rt"); given = dict(map(int, e.split(":")) for e in a[i + 1].split(",") if e); del a[i:i + 2]
    if "--pairs" in a: i = a.index("--pairs"); npairs = int(a[i + 1]); del a[i:i + 2]
    if "--k" in a: i = a.index("--k"); kk = int(a[i + 1]); del a[i:i + 2]
    if a[0] == "--table":
        T, gid, out, stmt = int(a[1]), a[3], a[4], None
    else:
        g = json.load(open(a[0]))["gap"]; m = TITLE.match(g.get("title") or "")
        if not m or g.get("kind") != "value": print("not this family", file=sys.stderr); sys.exit(3)
        T, gid, out = int(m[1]), g["id"], a[1]; stmt = None   # a value lease has no statement: tools/pnp.sh value writes V_<id>__k<k>
        mf = os.path.join(HERE, "..", "master", "leases", "value6mig", "%d.lean" % T)   # value6mig_cache.py: k = 13 on Miguel's engine, built and compiled on the box
        if os.environ.get("VALUE6MIG", "1") == "1" and os.path.exists(mf):
            src = open(mf, encoding="utf-8").read(); kk = int(re.search(r"V_meta_1__k(\d+)\b", src)[1])
            sid = "V_%s__k%d" % (gid[2:].replace("-", "_"), kk)
            src = src.replace("V_meta_1__k%d" % kk, sid); open(out, "w", encoding="utf-8").write(src)
            print("k=%d module=PEqualNP.Outside.%s mig bytes=%d" % (kk, sid, len(src.encode()))); return
    if mono(T): print("monotone table: sol_gen --value", file=sys.stderr); sys.exit(3)
    k, gates = live2(T)
    if not gates: print("no circuit <= 12 by live mode 2", file=sys.stderr); sys.exit(2)
    if kk and kk != k: print("live says k = %d, not %d" % (k, kk), file=sys.stderr); sys.exit(2)
    if k > KMAX: print("k = %d > VALUE6NM_KMAX %d" % (k, KMAX), file=sys.stderr); sys.exit(4)
    if k < KMIN: print("k = %d < VALUE6NM_KMIN %d: cole_gen / value6_gen" % (k, KMIN), file=sys.stderr); sys.exit(3)
    rt = None
    if k >= int(os.environ.get("VALUE6NM_RT_K", "12")) or given: rt = {**rt_bounds(T), **dict(map(int, e.split(":")) for e in os.environ.get("VALUE6NM_RT", "").split(",") if e), **given}; rt = {Z: L for Z, L in rt.items() if L >= 1}
    s, sid = build(gid, T, k, gates, pairs(T, npairs), stmt, rt=rt, diag=diag)
    if len(s.encode()) > 524288: print("%d bytes > 512 KiB" % len(s.encode()), file=sys.stderr); sys.exit(2)
    open(out, "w", encoding="utf-8").write(s)
    print("k=%d module=PEqualNP.Outside.%s pairs=%d rt=%d bytes=%d" % (k, sid, min(npairs, len(pairs(T, 10 ** 6))), len(rt or ()), len(s.encode())))

def demo():
    src = open(TPL, encoding="utf-8").read()
    bn = {}
    for m in re.finditer(r"^def bigNat_(\d+) : Nat := (.*)$", src, re.M):
        v = 0
        for h in re.findall(r"0x[0-9a-f]+", m.group(2)): v = (v << 64) | int(h, 16)
        bn[int(m.group(1))] = v
    NN = int(re.search(r"^def NN : Nat := (\d+)$", src, re.M).group(1))
    P = {(sum((bn[3 + i] >> c & 1) << i for i in range(6)), sum((bn[3 + i] >> (NN + c) & 1) << i for i in range(6))) for c in range(NN) if bn[0] >> c & 1}
    wl = re.search(r"^  ⟨\[(⟨\..*)\], \d+⟩$", src, re.M).group(1)
    gates = [(op, int(x), int(y or x)) for op, x, y in re.findall(r"⟨\.(and|or|not), \[(\d+)(?:, (\d+))?\]⟩", wl)]
    assert evalc(gates) == TT and len(gates) == TK
    s, _ = build("L-meta-76702", TT, TK, gates, P)
    assert s == src, next(i for i, (x, y) in enumerate(zip(s.split("\n"), src.split("\n"))) if x != y)
    k, g = live2(TT); assert k == TK and evalc(g) == TT
    s9, _ = build("L-meta-1", 12297783240940290303, 9, live2(12297783240940290303)[1], pairs(12297783240940290303, 50))
    assert "theorem root_hi : okT [] rt 0 9 [4, 5, 6, 7, 8]" in s9 and "obtain ⟨h4, h5, h6, h7, h8⟩ := h" in s9 and "x 0" in s9
    assert "· exact one h8)" in s9 and "· exact one h9" not in s9 and "decide (9 ≤ e.2)" in s9 and str(TT) not in s9
    print("value6nm_gen demo ok")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
