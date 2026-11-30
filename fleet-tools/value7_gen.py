#!/usr/bin/env python3
"""value7_gen.py: the seven-input `value` family "The 7-input function with table T has an AND/OR/NOT circuit of fan-in two
with at most VALUE gates, and none smaller" (kind value, ~2,500 units on 2026-11-30), for a MONOTONE table (2,435 of 2,470
titles): k = M, the AND/OR size, proved for every AND/OR/NOT circuit by the live-set separation engine of the open PR
#101717 (V_meta_104129__k10, itself adapted from Zigler #94173 / willakone #94225, Apache-2.0: the Sol engine family with
restrictions to 0 and 1, 14 cut masks), copied in templates/value7_engine_101717.lean. Only data changes.

  sat-venv/bin/python -I fleet-tools/value7_gen.py <lease.json> <out.lean> [--k K] [--witness JSON] [--witness-out JSON]   prints "k=K module=..."
  sat-venv/bin/python -I fleet-tools/value7_gen.py --table T --id L-meta-N <out.lean> [--k K]          dry, no lease
  sat-venv/bin/python -I fleet-tools/value7_gen.py --demo        regenerates 101717 from its table + witness, byte for byte

Data, all functions of the table (101717 reproduces bit for bit):
- coordinates = sol_gen.instance's rule at n = 7 (128 rows, then the separating pairs by t, then by f), where the pairs
  (t, 0) and (t, max false point) go to every minimal true point AND to the all-ones row 127 (101717's rule);
- cutMasks: 14, cut j < 7 = "x_j := 0", cut 7 + j = "x_j := 1" (as sol13_gen at 6 inputs);
- rt1 / rt2 / rt3 empty (101717 at k = 10 needs no restriction bound);
- roots chk [] rt 0 (k-1) t FF 1 for t < 4 one theorem each, t = 4..k-1 in one okT (101717's split);
- gfun / EG = the minimal true points; witness = an M-gate AND/OR circuit (lst mode 0, least size it finds).
A k above the true value, or a table the engine cannot separate without restriction bounds, fails at compile: the caller
(autosolve) then gets a failed check, never a wrong claim. Exit 3: not this family / not monotone; 2: no witness.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value7_engine_101717.lean")
TID, TT, TK = "V_meta_104129__k10", 340282365574059700407286202046028447744, 10
TWIT = [("or", 6, 5), ("or", 6, 2), ("or", 6, 1), ("and", 6, 1), ("and", 9, 0), ("or", 11, 10), ("or", 12, 3), ("and", 8, 13), ("or", 14, 4), ("and", 7, 15)]
N = 7; R = 1 << N; FULLT = 2 ** R - 1
TITLE = re.compile(r"^The 7-input function with table (\d+) has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller$")

def log(*a): print(*a, file=sys.stderr, flush=True)

def monotone(T): return all(not T >> r & 1 or T >> (r | 1 << i) & 1 for r in range(R) for i in range(N))

def instance(T):
    tv = lambda a: T >> a & 1
    ones = [a for a in range(R) if tv(a)]
    mins = [a for a in ones if all(not tv(a ^ (1 << i)) for i in range(N) if a >> i & 1)]
    maxs = [a for a in range(R) if not tv(a) and all(tv(a | (1 << i)) for i in range(N) if not a >> i & 1)]
    P = set()
    for t in ones:
        P |= {(t, t ^ (1 << i)) for i in range(N) if t >> i & 1 and not tv(t ^ (1 << i))}
        if t in mins or t == R - 1: P |= {(t, 0)} | {(t, f) for f in maxs}
    co = [(r, 0, "") for r in range(R)]
    for t in sorted({t for t, _ in P}):
        co += [(t, f, "A") for (u, f) in sorted(P) if u == t]; co.append((0, 0, "x"))
    for f in sorted({f for _, f in P}):
        co += [(t, f, "A") for (t, g) in sorted(P, key=lambda p: (p[1], p[0])) if g == f]; co.append((0, 0, "y"))
    NN = len(co)
    bits = lambda cond: sum(1 << c for c, x in enumerate(co) if cond(x))
    AA = bits(lambda x: x[2] == "A")
    sp = lambda fl, start: list(zip([start] + [c for c, x in enumerate(co) if x[2] == fl][:-1], [c for c, x in enumerate(co) if x[2] == fl]))
    segX = sp("x", R - 1)
    raw = [sum(((a >> i & 1) << c) | ((b >> i & 1) << (NN + c)) for c, (a, b, _) in enumerate(co)) for i in range(N)]
    keep = lambda c, j, v: co[c][2] in ("x", "y") or ((co[c][0] >> j & 1) == v and (c < R or (co[c][1] >> j & 1) == v))   # spacers never cut
    cuts = [sum(1 << c for c in range(NN) if not keep(c, i % N, i // N)) for i in range(2 * N)]
    return dict(NN=NN, AA=AA, HX=bits(lambda x: x[2] == "x"), HY=bits(lambda x: x[2] == "y"),
                TG=AA | sum(1 << r for r in range(R) if tv(r)), raw=raw, cuts=cuts, segX=segX, segY=sp("y", segX[-1][1]), mins=mins)

def big(x):   # 101717's format: Nat.lor (Nat.shiftLeft (... (0xMS) 64) 0x..) 64) 0xLS
    limbs = []
    while x: limbs.append(x & (2 ** 64 - 1)); x >>= 64
    limbs = limbs or [0]
    s = "(0x%x)" % limbs[-1] if len(limbs) > 1 else "0x%x" % limbs[-1]
    for i, l in enumerate(reversed(limbs[:-1])):
        s = "Nat.lor (Nat.shiftLeft %s 64) 0x%x" % (s, l)
        if i < len(limbs) - 2: s = "(" + s + ")"
    return s

def mono_x(m): return "(" + " && ".join("x %d" % i for i in range(N) if m >> i & 1) + ")"

def mono_r(m):
    v = ["rawP.getD %d 0" % i for i in range(N) if m >> i & 1]
    s = v[0]
    for w in v[1:]: s = "(%s &&& %s)" % (s, w)
    return s

def eg(mins):
    t = [mono_r(m) for m in mins]
    s = t[0] if len(t) == 1 or t[0].startswith("(") else "(%s)" % t[0]
    for w in t[1:]:
        s = "(%s ||| %s)" % (s, w if w.startswith("(") else "(%s)" % w)
    return s

def evaluate(gates, x):
    w = [x >> i & 1 for i in range(N)]
    for op, a, b in gates: w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[-1]

def lst_mono(T, G, secs, seed):
    try: o = subprocess.run([os.path.join(HERE, "lst"), "0", str(G), str(seed), str(secs), str(N), str(T >> 64), str(T & (2 ** 64 - 1))],
                            capture_output=True, text=True, timeout=secs + 10).stdout
    except subprocess.TimeoutExpired: return None
    if "FOUND" not in o: return None
    g = [(m[2].lower(), int(m[3]), int(m[4])) for m in re.finditer(r"^w(\d+) = (AND|OR)\(w(\d+),w(\d+)\)", o, re.M)]
    return g if len(g) == G and all(evaluate(g, r) == T >> r & 1 for r in range(R)) else None

def lst_race(T, G, secs, seeds):   # `seeds` lst runs at once; the first valid G-gate circuit stops the others
    import time as _t
    ps = [subprocess.Popen([os.path.join(HERE, "lst"), "0", str(G), str(s + 1), str(secs), str(N), str(T >> 64), str(T & (2 ** 64 - 1))],
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True) for s in range(seeds)]
    found, t_end = None, _t.time() + secs + 10
    try:
        while ps and found is None and _t.time() < t_end:
            for p in list(ps):
                if p.poll() is None: continue
                ps.remove(p); o = p.stdout.read()
                if "FOUND" not in o: continue
                g = [(m[2].lower(), int(m[3]), int(m[4])) for m in re.finditer(r"^w(\d+) = (AND|OR)\(w(\d+),w(\d+)\)", o, re.M)]
                if len(g) == G and all(evaluate(g, r) == T >> r & 1 for r in range(R)): found = g; break
            else: _t.sleep(0.2)
    finally:
        for p in ps: p.kill(); p.wait()
    return found

def witness(T, vmax):
    """least G where lst (AND/OR) finds a circuit. Starts at G = min(value_max, 16, VALUE7_KMAX (11)) with LST_TOP_SEEDS (4)
    seeds raced for LST_TOP_S (30) s (the first hit stops the others), then goes down (2 seeds raced, LST_S 8 s per G) while it finds one. Harness4
    2026-11-30: starting at 16 with 8 s x 2 seeds missed often and gave up at the top: 3 of 16 tables marked nowit had an
    11-gate witness (box, 4 seeds x 30 s at G = 11); and a witness above VALUE7_KMAX is never used (k > 11 not offered)."""
    top = min(vmax, 16, int(os.environ.get("VALUE7_KMAX", "11")))
    best = lst_race(T, top, int(os.environ.get("LST_TOP_S", "30")), int(os.environ.get("LST_TOP_SEEDS", "4")))
    if best is None: return None
    for G in range(top - 1, 0, -1):
        g = lst_race(T, G, int(os.environ.get("LST_S", "8")), 2)
        if g is None: break   # the engine proves >= k: the witness must be minimal as far as lst can tell
        best = g
    return best

def lean(T, k, gates, ident):
    src = open(TPL, encoding="utf-8").read()
    I = instance(T)
    def sub(pat, new, cnt=1):
        nonlocal src
        n = len(re.findall(pat, src, re.M)); assert n == cnt, (pat, n)
        src = re.sub(pat, lambda _: new, src, flags=re.M)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 10: I["TG"], **{3 + i: I["raw"][i] for i in range(N)}, **{11 + i: I["cuts"][i] for i in range(2 * N)}}
    for j, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % j, "def bigNat_%d : Nat := %s" % (j, big(v)))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % I["segX"])
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % I["segY"])
    sub(r"^def gfun \(x : Fin 7 → Bool\) : Bool := .*$", "def gfun (x : Fin 7 → Bool) : Bool := " + " || ".join(mono_x(m) for m in I["mins"]))
    sub(r"^def EG : ℕ := .*$", "def EG : ℕ := " + eg(I["mins"]))
    # roots: t < 4 one theorem each, t = 4..k-1 in one okT
    so = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    a = src.index(so + "theorem root_0 :"); b = src.index("open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit")
    lo = list(range(min(4, k))); hi = list(range(4, k))
    roots = "".join(so + "theorem root_%d : chk [] rt 0 %d %d FF 1 = false := by decide +kernel\n" % (t, k - 1, t) for t in lo)
    if hi: roots += so + "theorem root_hi : okT [] rt 0 %d %s = true := by decide +kernel\n" % (k, hi)
    roots += "lemma iroot : Imp [] 0 %d := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n" % k
    if hi:
        roots += ("  have h := root_hi\n  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h\n"
                  + ("  obtain ⟨%s⟩ := h\n" % ", ".join("h%d" % t for t in hi) if len(hi) > 1 else "  have h%d := h\n" % hi[0]))
    roots += "  interval_cases t\n" + "".join("  · exact one root_%d\n" % t for t in lo) + "".join("  · exact one h%d\n" % t for t in hi)
    roots = roots[:-1] + ")\n"
    src = src[:a] + roots + src[b:]
    wl = ", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates)
    sub(r"^  ⟨\[⟨\.(?:and|or), .*\], \d+⟩$", "  ⟨[%s], %d⟩" % (wl, N + len(gates) - 1))
    # k in the sevenin section and the final theorem
    a = src.index("section sevenin"); s2 = src[a:]
    s2 = s2.replace("HasCircuitSize 7 target %d" % TK, "HasCircuitSize 7 target %d" % k).replace("%d ≤ s" % TK, "%d ≤ s" % k)
    s2 = s2.replace("%d ≤ t" % TK, "%d ≤ t" % k).replace("%d ≤ gates.length" % TK, "%d ≤ gates.length" % k)
    s2 = s2.replace("(%d : ℕ)" % TT, "(%d : ℕ)" % T).replace("Nat.testBit (%d)" % TT, "Nat.testBit (%d)" % T)
    s2 = s2.replace("(%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) %d ∧" % (T, TK), "(%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) %d ∧" % (T, k))
    src = src[:a] + s2
    assert T == TT or str(TT) not in src
    return src.replace(TID, ident)

def generate(gid, T, k=None, gates=None, vmax=16):
    if not monotone(T): log("table not monotone"); sys.exit(3)
    cached = gates is not None
    if gates is None:
        gates = witness(T, vmax)
        if gates is None: log("lst: no AND/OR circuit within", vmax); sys.exit(2)
    k = k or len(gates)
    if len(gates) != k: log("witness has %d gates, k = %d" % (len(gates), k)); sys.exit(2)
    if k > vmax: log("AND/OR size %d > value_max %d: NOT saves gates, no route" % (k, vmax)); sys.exit(2)
    if k > int(os.environ.get("VALUE7_KMAX", "11")) and not cached:   # k = 13 peaked at 17 GB and failed; k = 12 2 ok / 2 fail on the box and 104797 failed at check (08:53): only with a cached ok witness
        log("k = %d > VALUE7_KMAX (no cached ok witness): not tried" % k); sys.exit(2)
    ident = "V_%s__k%d" % (gid[2:].replace("-", "_"), k)
    return k, ident, lean(T, k, gates, ident), gates

def main(a):
    arg = lambda key: a[a.index(key) + 1] if key in a else None
    if a == ["--demo"]:
        P = os.environ.get("V7_DEMO_SRC")   # the PR file itself, to compare (not kept in the repo)
        k, ident, text, _ = generate("L-meta-104129", TT, TK, TWIT)
        import hashlib
        ok = ident == TID and hashlib.sha256(text.encode()).hexdigest() == "a36d20b668832ed906bbe9b2fc5ee2a96d3ea32c6b5cb64de2e5abe314a5d4fe" and (P is None or text == open(P, encoding="utf-8").read())
        if os.environ.get("V7_DEMO_OUT"): open(os.environ["V7_DEMO_OUT"], "w", encoding="utf-8").write(text)
        print("value7_gen demo", "ok" if ok else "FAILED", "(%d bytes, sha256 of PR 101717's file)" % len(text.encode()))
        sys.exit(0 if ok else 1)
    gates = [tuple(g) for g in json.load(open(arg("--witness")))] if arg("--witness") else None
    k = int(arg("--k")) if arg("--k") else None
    if a[0] == "--table":
        T, gid, vmax = int(a[1]), arg("--id"), 16
    else:
        g = json.load(open(a[0]))["gap"]
        m = TITLE.match(g.get("title", ""))
        if g.get("kind") != "value" or not m: log("not a seven-input value lease"); sys.exit(3)
        T, gid = int(m[1]), g["id"]
        vmax = g.get("value_max") if type(g.get("value_max")) is int else 16
        if (g.get("imports") or ["PEqualNP.Defs"]) != ["PEqualNP.Defs"] and "PEqualNP.Defs" not in (g.get("imports") or []): log("imports", g.get("imports")); sys.exit(3)
    k, ident, text, gates = generate(gid, T, k, gates, vmax)
    open(a[-1], "w", encoding="utf-8").write(text)
    if arg("--witness-out"): json.dump(gates, open(arg("--witness-out"), "w"))
    log("%s: %d bytes" % (a[-1], len(text.encode())))
    print("k=%d module=PEqualNP.Outside.%s" % (k, ident))

if __name__ == "__main__":
    main(sys.argv[1:])
