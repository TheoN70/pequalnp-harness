#!/usr/bin/env python3
"""rep_value_gen.py: value units "n-by-n table T on one active row and one active column needs exactly VALUE gates" (one-a-side
Represents, ReadsBack 2n), signed (FanInTwo, AND/OR/NOT: the 5x5 family) or AND/OR only (Monotone2: the 6x6 family of
2026-12-01 17:40), on the live-set "CircP" engine of Ming-Chih Kao's merged V_meta_123906__k9 (#133031; open-goat/
pequalnp-proofs, Apache-2.0; the same engine as Anton Eklund's V_meta_123890__k10 #133210 and Hemmurs' L_meta_60536), copied
in templates/value_rep_kao_123906.lean. Per unit only data changes:
  P = |T| * |F| (every (true cell, false cell) pair: those sharing a row or a column first, then the others, each in row-major
  order), rows2P = the true cells then the false cells, bigNat_0..3 = 2^P - 1, 2^P, 2^2P - 1, 2^2P - 2^P, bigNat_4.. = the 2n
  row / column words over the 2P positions, NT (true: NOT allowed), the table, the witness circuit, k (upper k, lower k - 1).
The engine proves "no circuit of <= k - 1 gates" by one in-kernel `roots_ok` (k = 9 merged; larger k untested, may need the
sharded form of #133210). AND/OR: `NT := false`, the statement's Monotone2 and a glue lemma Monotone2 -> okGateN.

usage: rep_value_gen.py <lease.json> <out.lean> [--k K] [--circuit JSON]   (value lease: the gap's `template`; prints `k=K module=M`)
       rep_value_gen.py --demo        regenerates Kao's six merged k = 9 files byte for byte (with their own witnesses)
k: --k, else the least size of a circuit found (AND/OR: liverep exact; signed: circsat race down to UNSAT), witness from the same search.
Exit 0 written, 2 no circuit / k above REP_VALUE_KMAX (10), 3 not this family.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value_rep_kao_123906.lean")
TPL_SID, TPL_T, TPL_N, TPL_K = "V_meta_123906__k9", 16133351, 5, 9

TEMPLATE_RE = re.compile(r"\(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit,\s*PEqualNP\.MetaComplexity\.(FanInTwo|Monotone2) C ∧\s*"
                         r"PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧\s*C\.size ≤ @@VALUE@@ ∧\s*"
                         r"PEqualNP\.Represents\.Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\) C\) ∧")


def big(x):
    limbs = []
    while True:
        limbs.insert(0, x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    s = hex(limbs[0])
    for l in limbs[1:]: s = "Nat.lor (Nat.shiftLeft (%s) 64) %s" % (s, hex(l))
    return s


def data(n, T):
    C = [(u, v) for u in range(n) for v in range(n)]
    Tc = [c for c in C if T >> (n * c[0] + c[1]) & 1]; Fc = [c for c in C if not T >> (n * c[0] + c[1]) & 1]
    near = [(a, b) for a in Tc for b in Fc if a[0] == b[0] or a[1] == b[1]]
    far = [(a, b) for a in Tc for b in Fc if a[0] != b[0] and a[1] != b[1]]
    prs = near + far; P = len(prs)
    pos = [a for a, _ in prs] + [b for _, b in prs]
    words = [sum(1 << k for k, (u, v) in enumerate(pos) if (u == j if j < n else v == j - n)) for j in range(2 * n)]
    return P, pos, words


def wit_line(c):
    g = ", ".join("⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in c["gates"])
    return "def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩" % (g, c["output"])


def render(sid, n, T, k, signed, circ, tpl=None):
    t = tpl if tpl is not None else open(TPL).read()
    P, pos, words = data(n, T)
    if P == 0: raise SystemExit("constant table")
    head, rest = t.split("def P : ℕ := ", 1)
    bigs = [2 ** P - 1, 2 ** P, 2 ** (2 * P) - 1, 2 ** (2 * P) - 2 ** P] + words
    head = re.sub(r"(def bigNat_\d+ : Nat := .*\n)+", "".join("def bigNat_%d : Nat := %s\n" % (i, big(x)) for i, x in enumerate(bigs)), head, count=1)
    rest = re.sub(r"^\d+\n", "%d\n" % P, rest, count=1)
    t = head + "def P : ℕ := " + rest
    t = t.replace("def NT : Bool := true", "def NT : Bool := %s" % ("true" if signed else "false"))
    t = re.sub(r"def rows2P : List \(Fin 5 × Fin 5\) := \[.*\]", "def rows2P : List (Fin %d × Fin %d) := [%s]" % (n, n, ",".join("(%d,%d)" % c for c in pos)), t)
    t = t.replace("def oneRow (p : Fin 5 × Fin 5)", "def oneRow (p : Fin %d × Fin %d)" % (n, n))
    i = t.index("def INP2P")
    a, b = t[:i], t[i:]
    b = re.sub(r"def INP2P : List ℕ := \[.*\]", "def INP2P : List ℕ := [%s]" % ",".join("bigNat_%d" % (4 + j) for j in range(2 * n)), b)
    b = re.sub(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := .*", "@@WIT@@", b)
    b = b.replace(str(TPL_T), "@@T@@")
    b = re.sub(r"\b8\b", "@@K1@@", b); b = re.sub(r"\b9\b", "@@K@@", b); b = re.sub(r"\b10\b", "@@N2@@", b); b = re.sub(r"\b5\b", "@@N@@", b)
    b = re.sub(r"rcases hg with (rfl \| )*rfl <;> simp", "rcases hg with %s <;> simp" % " | ".join(["rfl"] * len(circ["gates"])), b)
    if not signed:   # AND/OR: the statement's Monotone2, and Monotone2 -> okGateN for refute_core (NT = false)
        b = b.replace("PEqualNP.MetaComplexity.FanInTwo", "PEqualNP.MetaComplexity.Monotone2")
        b = re.sub(r"\(fun g hg => ⟨\(hC g hg\)\.1, \(hC g hg\)\.2, by simp \[[^\]]*\]⟩\)",
                   "(fun g hg => by\n    obtain ⟨h1, h2⟩ := hC g hg\n    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1\n"
                   "    refine ⟨?_, h2, fun _ => ?_⟩ <;> rcases h1 with h | h <;> simp [h])", b)
    b = (b.replace("@@WIT@@", wit_line(circ)).replace("@@T@@", str(T)).replace("@@K1@@", str(k - 1)).replace("@@K@@", str(k))
          .replace("@@N2@@", str(2 * n)).replace("@@N@@", str(n)))
    return (a + b).replace(TPL_SID, sid)


def search(n, T, signed, kmax):
    """(k, circuit): the least size found. AND/OR: liverep (exact); signed: circsat race from the AND/OR size down."""
    import autosolve as A, circuit2lean as c2l
    best = None
    for kk in range(1, kmax + 1):
        c = A.liverep(n, n, T, kk, 60)
        if c is None: break
        if c is not False: best = c; break
    if not signed: return (len(best["gates"]), best) if best else (None, None)
    pts = c2l.one_a_side(n, n, T); table = sum(1 << r for r, v in pts if v); rows = [r for r, _ in pts]
    if best is None:   # no AND/OR circuit within kmax: the signed race at kmax itself first
        c = A.race_circsat(2 * n, kmax, table, rows, False, 6, 90)
        if c is None or c == "timeout": return None, None
        best = c
    k = len(best["gates"])
    while k > 1:
        c = A.race_circsat(2 * n, k - 1, table, rows, False, 6, 90)
        if c == "timeout": return None, None   # k - 1 neither found nor refuted: k is not known minimal, no claim
        if c is None: break                    # UNSAT at k - 1: k is the signed value
        best, k = c, len(c["gates"])
    return (len(best["gates"]), best) if best else (None, None)


def main(a):
    from gen_common import write, die, OTHER, NOTHING
    d = json.load(open(a[0], encoding="utf-8")); gg = d.get("gap", d)   # a value lease has `template`, no `statement`
    class G: pass
    g = G(); g.id = str(gg.get("id", "")); raw = gg.get("template") or gg.get("statement") or ""
    if not re.fullmatch(r"L-[a-z]+-\d+", g.id): die(OTHER, "bad lease JSON")
    m = TEMPLATE_RE.search(re.sub(r"\s+", " ", raw).replace("( ", "(")) or TEMPLATE_RE.search(raw)
    if not m or m[3] != m[4] or m[3] != m[6] or int(m[2]) != 2 * int(m[3]): die(OTHER, "%s: not the one-a-side value family" % g.id)
    signed, n, T = m[1] == "FanInTwo", int(m[3]), int(m[5])
    kmax = int(os.environ.get("REP_VALUE_KMAX", 10))   # k = 10 (6x6, P = 308) 5.6 GB; k = 11 13.1 GB: over the 12G local check
    circ = json.loads(a[a.index("--circuit") + 1]) if "--circuit" in a else None
    k = int(a[a.index("--k") + 1]) if "--k" in a else None
    if circ is None:
        k2, circ = search(n, T, signed, kmax + 1)
        if circ is None: die(NOTHING, "%s: no circuit of <= %d gates found" % (g.id, kmax + 1))
        k = k or k2
    if k > kmax: die(NOTHING, "%s: k = %d above REP_VALUE_KMAX %d" % (g.id, k, kmax))
    sid = "V_%s__k%d" % (g.id.replace("-", "_").replace("L_", "", 1), k)
    write(a[1], render(sid, n, T, k, signed, circ))
    print("k=%d module=PEqualNP.Outside.%s" % (k, sid))


def demo():
    import subprocess
    clone = os.path.join(HERE, "..", "..", "pequalnp-proofs")
    tpl = open(TPL).read(); n_ok = 0
    for sid in ("V_meta_123651__k9", "V_meta_123713__k9", "V_meta_123810__k9", "V_meta_123906__k9", "V_meta_123923__k9", "V_meta_123953__k9"):
        ref = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % sid], capture_output=True, text=True).stdout
        if not ref: print("skip %s (not on upstream/main here)" % sid); continue
        T = int(re.search(r"lemma hGOAL_eq : enc \(rows2P\.map \(fun p => \((\d+) : ℕ\)", ref)[1])
        w = re.search(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := ⟨\[(.*)\], (\d+)⟩", ref)
        gates = [[op, [int(x) for x in args.split(",")]] for op, args in re.findall(r"GateOp\.(\w+), \[([\d, ]+)\]⟩", w[1])]
        out = render(sid, 5, T, 9, True, {"gates": gates, "output": int(w[2])}, tpl)
        assert out == ref, "%s differs at char %d" % (sid, next(i for i, (x, y) in enumerate(zip(out, ref)) if x != y))
        n_ok += 1
    assert n_ok >= 1
    print("rep_value_gen demo ok (%d merged files regenerated byte for byte)" % n_ok)


if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
