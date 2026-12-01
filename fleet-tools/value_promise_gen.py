#!/usr/bin/env python3
"""value_promise_gen.py: the value family "On one active row and one active column, table T needs exactly VALUE AND/OR/NOT
gates of fan-in at most two" (kind value, ~103 pts, 300+ units on 2026-12-01): k = the least size of a FanInTwo circuit
representing T on the 25 one-a-side promise rows (left u = wire u, right v = wire 5 + v), proved both ways:
- upper: a k-gate witness, FanInTwo by simp, ReadsBack 10 and Represents by decide;
- lower: Lomchat's open PR #133136 (V_meta_123808__k7, open-goat/pequalnp-proofs), our value7 engine (Zigler's live-set
  Sol variant, #101717) adapted to 10 inputs on the promise rows, copied in templates/value_promise_133136.lean. Only data
  changes: the instance (the 25 rows, then every (true row, false row) pair, grouped by true row then by false row, a
  spacer after each group; 10 raw vectors), the 10 cut masks "x_j := 0" (spacers never cut), segsX / segsY, the roots
  `chk [] cuts 0 (k-1) t FF 1` for t < k, the witness and k. --demo rebuilds #133136 byte for byte from its table.
k: the circsat race (autosolve.race_circsat, NOT allowed, the 25 rows) down from value_max, one gate fewer each time
until UNSAT or a time-out (VP_K_S, 90 s per k): SAT is fast, UNSAT at k - 1 is not (60 s+ at k = 8 on board tables). The
engine proves the lower bound in Lean, so a k one too high only fails to compile (no claim).

usage: sat-venv/bin/python -I value_promise_gen.py <lease.json> <out.lean> [--witness JSON]   |   --demo
Prints "k=K module=PEqualNP.Outside.V_meta_<id>__k<K>" (autosolve's value branch then runs tools/pnp.sh value <id> <K>).
Exit 0 written, 2 no k (race time-out, k > value_max, over 512 KiB), 3 not this family.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value_promise_133136.lean")
TID, TT, TK = "V_meta_123808__k7", 15829025, 7
TWIT = [("or", [2, 3]), ("and", [6, 10]), ("or", [5, 4]), ("or", [2, 9]), ("not", [13]), ("and", [12, 14]), ("or", [11, 15])]
TITLE = re.compile(r"^On one active row and one active column, table (\d+) needs exactly VALUE AND/OR/NOT gates of fan-in at most two$")
N, R = 10, 25

def inp(a, i): u, v = divmod(a, 5); return int(i == u or i == 5 + v)

def instance(T):
    tv = lambda a: T >> a & 1
    P = sorted((t, f) for t in range(R) if tv(t) for f in range(R) if not tv(f))
    co = [(r, None, "") for r in range(R)]
    for t in sorted({t for t, _ in P}):
        co += [(t, f, "A") for (u, f) in P if u == t]; co.append((None, None, "x"))
    for f in sorted({f for _, f in P}):
        co += [(t, f, "A") for (t, g) in sorted(P, key=lambda p: (p[1], p[0])) if g == f]; co.append((None, None, "y"))
    NN = len(co); bits = lambda cond: sum(1 << c for c, x in enumerate(co) if cond(x))
    AA = bits(lambda x: x[2] == "A")
    val = lambda a, i: 0 if a is None else inp(a, i)
    raw = [sum((val(a, i) << c) | (val(b, i) << (NN + c)) for c, (a, b, _) in enumerate(co)) for i in range(N)]
    keep = lambda c, j: co[c][2] in ("x", "y") or (inp(co[c][0], j) == 0 and (c < R or inp(co[c][1], j) == 0))   # spacers never cut
    cuts = [sum(1 << c for c in range(NN) if not keep(c, j)) for j in range(N)]
    sp = lambda fl, start: list(zip([start] + [c for c, x in enumerate(co) if x[2] == fl][:-1], [c for c, x in enumerate(co) if x[2] == fl]))
    segX = sp("x", R - 1)
    return dict(NN=NN, AA=AA, HX=bits(lambda x: x[2] == "x"), HY=bits(lambda x: x[2] == "y"),
                TG=AA | sum(1 << r for r in range(R) if tv(r)), raw=raw, cuts=cuts, segX=segX, segY=sp("y", segX[-1][1]))

def big(x):   # #133136's format: 63-bit limbs, (Nat.lor (Nat.shiftLeft <higher> 63) 0x<low>)
    limbs = []
    while True:
        limbs.append(x & (2 ** 63 - 1)); x >>= 63
        if not x: break
    s = "0x%x" % limbs[-1]
    for l in reversed(limbs[:-1]): s = "(Nat.lor (Nat.shiftLeft %s 63) 0x%x)" % (s, l)
    return s

def wit_lines(gates):
    g = ["⟨GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in gates]
    rows = [", ".join(g[i:i + 2]) for i in range(0, len(g), 2)]
    return "  ⟨[" + ",\n    ".join(rows) + "], %d⟩" % (N + len(gates) - 1)

def build(gid, T, k, gates, template):
    ident = "V_%s__k%d" % (gid.replace("L-", "").replace("-", "_"), k)
    s = open(TPL, encoding="utf-8").read()
    I = instance(T)
    def sub(pat, new, cnt=1):
        nonlocal s
        n = len(re.findall(pat, s, re.M)); assert n == cnt, (pat, n)
        s = re.sub(pat, lambda _: new, s, flags=re.M)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 13: I["TG"], **{3 + i: I["raw"][i] for i in range(N)}}
    for j, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % j, "def bigNat_%d : Nat := %s" % (j, big(v)))
    sub(r"^def cutMasks : List ℕ := .*$", "def cutMasks : List ℕ := [%s]" % ", ".join(big(c) for c in I["cuts"]))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % I["segX"])
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % I["segY"])
    so = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    parts = int(os.environ.get("VP_PARTS", "9")) if k >= int(os.environ.get("VP_SPLIT_K", "10")) else 0
    if not parts:
        roots = "".join(so + "lemma root%d : chk [] cuts 0 %d %d FF 1 = false := by decide +kernel\n" % (t, k - 1, t) for t in range(k))
    else:   # k >= 10 (k = 11-14 passed 12 GB unsplit): each root's chk cut over `parts` groups of the MM = 53 hash buckets + the
        # phase-1 part, as sol13_gen does on 49521's engine; imp_ts takes any cover M with mFull M (each bucket, and a p.2 = 1)
        MM = 53; P = [(sum(1 << r for r in range(MM) if r % parts == i), 0) for i in range(parts)] + [(0, 1)]
        ps = ", ".join("((0x%x), %d)" % p for p in P); roots = ""
        for t in range(k):
            roots += "".join(so + "theorem root%dc%d : chk [] cuts 0 %d %d (0x%x) %d = false := by decide +kernel\n" % (t, i, k - 1, t, h, ph) for i, (h, ph) in enumerate(P))
            roots += so + "theorem root%dfull : mFull [%s] = true := by decide +kernel\n" % (t, ps)
            roots += ("lemma root%d : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] cuts 0 %d %d p.1 p.2 = false := by\n" % (t, k - 1, t) +
                      "  refine ⟨[%s], root%dfull, fun p hp => ?_⟩\n" % (ps, t) +
                      "  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n" +
                      "  rcases hp with " + " | ".join(["h"] * len(P)) + "\n" + "".join("  · subst h; exact root%dc%d\n" % (t, i) for i in range(len(P))))
    a, b = s.index(so + "lemma root0 "), s.index("lemma iroot ")
    s = s[:a] + roots + s[b:]
    sub(r"^lemma iroot : Imp 0 7 ", "lemma iroot : Imp 0 %d " % k)
    a, b = s.index("  match t with\n"), s.index("  | _ + 7 => omega)")
    s = s[:a] + "  match t with\n" + "".join("  | %d => exact %sroot%d\n" % (t, "" if parts else "one ", t) for t in range(k)) + s[b:]
    sub(r"^  \| _ \+ 7 => omega\)$", "  | _ + %d => omega)" % k)
    a = s.index("def witness : Circuit :=\n") + len("def witness : Circuit :=\n"); b = s.index("\n", s.index("], 16⟩", a))
    s = s[:a] + wit_lines(gates) + s[b:]
    assert s.count("\n  C.size ≤ 7 ∧\n") == 2   # in upper, and in the statement (rebuilt below from the lease)
    s = s.replace("\n  C.size ≤ 7 ∧\n", "\n  C.size ≤ %d ∧\n" % k, 1)
    h = "theorem PEqualNP.Outside.%s : " % TID; a = s.index(h) + len(h); b = s.index(" := by\n", a)
    s = s[:a] + "(" + template.replace("@@VALUE@@", str(k)) + ")" + s[b:]
    s = re.sub(r"\b%d\b" % TT, str(T), s.replace(TID, ident))
    return ident, s

def check(T, gates):
    for u in range(5):
        for v in range(5):
            w = [int(i == u or i == 5 + v) for i in range(N)]
            for op, a in gates: w.append(w[a[0]] & w[a[1]] if op == "and" else w[a[0]] | w[a[1]] if op == "or" else 1 - w[a[0]])
            if w[-1] != T >> (5 * u + v) & 1: return False
    return all(x < N + j for j, (_, a) in enumerate(gates) for x in a)   # earlier wires only (ReadsBack)

def least(T, kmax, secs):
    """a witness of the least size the race can reach: down from kmax (SAT is fast, UNSAT at k - 1 slow: 60 s+ at
    k = 8 on board tables), one gate fewer each time, until UNSAT or a time-out. The Lean engine proves the lower bound
    itself, so a time-out that hides a smaller circuit only makes the compile fail (no claim), never a wrong proof."""
    import circuit2lean as c2l, autosolve
    pts = c2l.one_a_side(5, 5, T); rows = [r for r, _ in pts]; tab = sum(1 << r for r, v in pts if v)
    best, k = None, kmax
    lr = autosolve.liverep(5, 5, T, kmax, 60)   # exact AND/OR size in seconds: the start (a NOT may save gates below it)
    if lr: best = [(op, list(a)) for op, a in lr["gates"]]; k = len(best) - 1
    while k >= 1:
        c = autosolve.race_circsat(N, k, tab, rows, False, par=int(os.environ.get("VP_PAR", "6")), timeout=secs)
        if c == "timeout": print("race time-out at k = %d: k = %s taken (the compile decides)" % (k, best and len(best)), file=sys.stderr); break
        if not c: break
        best = [(op, list(a)) for op, a in c["gates"]]; k = len(best) - 1
    return best

def main(a):
    g = json.load(open(a[0]))["gap"]; m = TITLE.match(g.get("title") or "")
    tpl = g.get("template") or ""
    if not m or g.get("kind") != "value" or "Nat.testBit %s (5 * i.val + j.val)" % m[1] not in tpl \
            or "MetaComplexity.FanInTwo C" not in tpl or "Monotone2" in tpl or "(i : Fin 5) (j : Fin 5)" not in tpl:   # signed 5x5 only
        print("not this value family", file=sys.stderr); sys.exit(3)
    T = int(m[1])
    if "--witness" in a: gates = [(op, list(x)) for op, x in json.load(open(a[a.index("--witness") + 1]))]
    else: gates = least(T, int(g.get("value_max") or 11), float(os.environ.get("VP_K_S", "90")))
    if not gates or not check(T, gates): print("no witness within value_max", file=sys.stderr); sys.exit(2)
    k = len(gates)
    ident, s = build(g["id"], T, k, gates, tpl)
    if len(s.encode()) > 512 * 1024: print("over 512 KiB", file=sys.stderr); sys.exit(2)
    open(a[1], "w", encoding="utf-8").write(s)
    print("k=%d module=PEqualNP.Outside.%s" % (k, ident))

def demo():
    ref = open(TPL, encoding="utf-8").read()
    h = "theorem PEqualNP.Outside.%s : (" % TID; a = ref.index(h) + len(h); tpl = ref[a:ref.index(" := by\n", a) - 1].replace("C.size ≤ 7 ∧", "C.size ≤ @@VALUE@@ ∧").replace("  7 ≤ C.size", "  @@VALUE@@ ≤ C.size")
    ident, s = build("L-meta-123808", TT, TK, TWIT, tpl)
    assert ident == TID and s == ref, "133136 not rebuilt"
    assert check(TT, TWIT)
    _, s8 = build("L-meta-123811", 15862817, 8, TWIT + [("or", [16, 16])], tpl.replace(str(TT), "15862817"))
    assert "lemma root7 : chk [] cuts 0 7 7 FF 1" in s8 and "| _ + 8 => omega)" in s8 and "V_meta_123811__k8" in s8 and str(TT) not in s8
    print("value_promise_gen demo ok: 133136 rebuilt byte for byte")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
