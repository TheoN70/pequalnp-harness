#!/usr/bin/env python3
"""grayboy_gen.py: signed 5x5 value units ("On one active row and one active column, table T needs exactly VALUE AND/OR/NOT
gates", the family of value_promise_gen.py) at k = 11, on grayboywilliams' engine: an evolution of Lomchat's engine (#133136, our
templates/value_promise_133136.lean) whose restriction-bound tables and split roots keep k = 11 within 4.5 GB / 74 s
(open-goat/pequalnp-proofs, Apache-2.0). Source files: merged V_meta_123603, 123617, 123629, 123731, 123789, 123793, 123853, 123874
(__k11, grayboywilliams) and his open #134390 / #134346 / #134341; the template is the merged V_meta_123603__k11
(templates/value_rep_grayboy_123603.lean). Decode notes: harness2-grayboy-engine-decode.md (shared notes folder).

Per unit only data changes (113 of 764 declarations):
  - the instance, closed form, identical to value_promise_gen.instance(T): bigNat_0..13 (AA, HX, HY, 10 raw words, TG), NN, segsX,
    segsY, cutMasks (all eight merged files reproduce);
  - the 175 restriction bounds allB: (mask of inputs cut to 0, bound) for the 10 singles (row1g*), 45 pairs (row2g*, groups of 4)
    and 120 triples (row3g*, groups of 4), masks in itertools.combinations order; `rt` = the top 60 of allB by (-bound, popcount,
    mask) (all eight files). Soundness is checked in the kernel: triples directly (okE (pr [] e)), pairs from the triples, singles
    from both, the root from the top 60 (imp_ts), so a bound is valid iff okE accepts it; the maximal ones are found by a compile fit;
  - the roots: for each t < k one `chk bcBounds rt 0 (k-1) t FF 1 = false`, except the t = 1 and t = 2 cases that are split into
    residue-class cases (mask, phase) covering every position (mFull), the last one the empty mask with phase 1;
  - the table, the witness circuit, k.
STATUS: `render` + `extract` + `--demo` (byte-for-byte regeneration of the eight merged files from their own bounds, splits and
witness). The bounds fit (okE by box compiles) is NOT written yet: a unit cannot be generated from its table alone.
"""
import itertools, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value_rep_grayboy_123603.lean")
TPL_SID, TPL_T, TPL_K = "V_meta_123603__k11", 9639010, 11
N = 10


def limbs(x):
    L = []
    while True:
        L.insert(0, x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    return L


def big(x):   # his format: 64-bit limbs, the top one in double parentheses when there are two or more
    L = limbs(x); s = "(%s)" % hex(L[0]) if len(L) > 1 else hex(L[0])
    for l in L[1:]: s = "Nat.lor (Nat.shiftLeft (%s) 64) %s" % (s, hex(l))
    return s


def val(expr):
    v = 0
    for h in re.findall(r"0x[0-9a-f]+", expr): v = (v << 64) | int(h, 16)
    return v


def combos():
    """The cut sets in file order: singles, pairs, triples (itertools.combinations of the 10 inputs), as bit masks."""
    return {m: [sum(1 << j for j in c) for c in itertools.combinations(range(N), m)] for m in (1, 2, 3)}


def rt_of(allB):
    """The roots' bound list: the top 60 of allB by (-bound, popcount, mask)."""
    pc = lambda m: bin(m).count("1")
    return sorted(allB.items(), key=lambda e: (-e[1], pc(e[0]), e[0]))[:60]


def row_lines(allB):
    out, C = [], combos()
    for lvl, per in ((3, 4), (2, 4), (1, 1)):
        ms = C[lvl]
        for g in range(0, len(ms), per):
            out.append("def row%dg%d : List (ℕ × ℕ) := [%s]" % (lvl, g // per, ", ".join("(%d, %d)" % (m, allB[m]) for m in ms[g:g + per])))
    return out


def root_text(k, splits):
    """From `theorem rt_t0ok` to the iroot lemma: one chk per t < k, t in `splits` cut into (mask, phase) cases."""
    opt = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    s = ""
    for t in range(k):
        cases = splits.get(t)
        if not cases:
            s += opt + "theorem rt_t%dok : chk bcBounds rt 0 %d %d FF 1 = false := by decide +kernel\n" % (t, k - 1, t)
            s += "lemma rt_t%d : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD false bcBounds rt 0 %d %d p.1 p.2 = false := one rt_t%dok\n" % (t, k - 1, t, t)
            continue
        for i, (m, ph) in enumerate(cases):
            s += opt + "theorem rt_t%dc%d : chk bcBounds rt 0 %d %d (0x%x) %d = false := by decide +kernel\n" % (t, i, k - 1, t, m, ph)
        lst = ", ".join("((0x%x), %d)" % (m, ph) for m, ph in cases)
        s += opt + "theorem rt_t%dfull : mFull [%s] = true := by decide +kernel\n" % (t, lst)
        s += "lemma rt_t%d : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD false bcBounds rt 0 %d %d p.1 p.2 = false := by\n" % (t, k - 1, t)
        s += "  refine ⟨[%s], rt_t%dfull, fun p hp => ?_⟩\n" % (lst, t)
        s += "  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n"
        s += "  rcases hp with %s\n" % " | ".join(["h"] * len(cases))
        for i in range(len(cases)): s += "  · subst h; exact rt_t%dc%d\n" % (t, i)
    s += "lemma iroot : Imp 0 %d := imp_ts bc_p ibc root_p (by omega) ir (fun t ht => by\n  match t with\n" % k
    for t in range(k): s += "  | %d => exact rt_t%d\n" % (t, t)
    s += "  | _ + %d => omega)\n" % k
    return s


def wit_text(gates):
    g = ",\n    ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in gates)
    d = "def wit_circuit : PEqualNP.CircuitLowerBounds.Circuit :=\n  ⟨[%s], %d⟩\n" % (g, N + len(gates) - 1)
    return d


def render(sid, T, k, allB, splits, gates, tpl=None):
    if k != TPL_K: raise SystemExit("rep: only k = %d is wired (template %s)" % (TPL_K, TPL_SID))
    from value_promise_gen import instance
    s = tpl if tpl is not None else open(TPL, encoding="utf-8").read()
    I = instance(T)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 13: I["TG"], **{3 + i: I["raw"][i] for i in range(N)}}
    def sub(pat, new, cnt=1):
        nonlocal s
        n = len(re.findall(pat, s, re.M)); assert n == cnt, (pat, n, cnt)
        s = re.sub(pat, lambda _: new, s, flags=re.M)
    for j, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % j, "def bigNat_%d : Nat := %s" % (j, big(v)))
    sub(r"^def cutMasks : List ℕ := .*$", "def cutMasks : List ℕ := [%s]" % ", ".join("(%s)" % big(c) for c in I["cuts"]))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % I["segX"])
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % I["segY"])
    rows = row_lines(allB)
    for line in rows:
        name = re.match(r"def (row\dg\d+) ", line)[1]; sub(r"^def %s : List \(ℕ × ℕ\) := .*$" % name, line)
    sub(r"^def rt : List \(ℕ × ℕ\) := .*$", "def rt : List (ℕ × ℕ) := [%s]" % ", ".join("(%d, %d)" % e for e in rt_of(allB)))
    a = s.index("theorem rt_t0ok"); a = s.rindex("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n", 0, a)
    b = s.index("open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit")
    s = s[:a] + root_text(k, splits) + s[b:]
    a = s.index("def wit_circuit"); b = s.index("\ntheorem wit_gates")
    s = s[:a] + wit_text(gates) + s[b:]
    s = re.sub(r"(simp only \[wit_circuit, List\.mem_cons, List\.not_mem_nil, or_false\] at hg\n  rcases hg with )[^<]*(<;> exact)",
               lambda m: m[1] + " | ".join(["rfl"] * len(gates)) + " " + m[2], s, count=1)
    s = s.replace(str(TPL_T), str(T)).replace(TPL_SID, sid)
    return s


def extract(text):
    """(T, k, allB, splits, gates) of a file in this format."""
    T = int(re.search(r"def twoGoal \(i j : Fin 5\) : Bool :=\n  \((\d+) : ℕ\)", text)[1])
    k = int(re.search(r"C\.size ≤ (\d+) ∧", text)[1])
    allB = {}
    for lvl in (1, 2, 3):
        for m in re.finditer(r"^def row%dg\d+ : List \(ℕ × ℕ\) := (.*)$" % lvl, text, re.M):
            for a, b in re.findall(r"\((\d+), (\d+)\)", m[1]): allB[int(a)] = int(b)
    splits = {}
    for m in re.finditer(r"theorem rt_t(\d+)c(\d+) : chk bcBounds rt 0 \d+ \d+ \(0x([0-9a-f]+)\) (\d) = false", text):
        splits.setdefault(int(m[1]), []).append((int(m[3], 16), int(m[4])))
    w = re.search(r"def wit_circuit : PEqualNP\.CircuitLowerBounds\.Circuit :=\n  ⟨\[(.*?)\], \d+⟩\n", text, re.S)[1]
    gates = [[op, [int(x) for x in a.split(",")]] for op, a in re.findall(r"⟨\.(\w+), \[([\d, ]*)\]⟩", w)]
    return T, k, allB, splits, gates


def demo():
    import glob, subprocess
    clone = os.path.join(HERE, "..", "..", "pequalnp-proofs")
    files = ["V_meta_123603__k11", "V_meta_123617__k11", "V_meta_123629__k11", "V_meta_123731__k11", "V_meta_123789__k11",
             "V_meta_123793__k11", "V_meta_123853__k11", "V_meta_123874__k11"]
    tpl = open(TPL, encoding="utf-8").read(); ok = 0
    for sid in files:
        ref = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % sid], capture_output=True, text=True).stdout
        if not ref: print("skip %s (not on upstream/main here)" % sid); continue
        T, k, allB, splits, gates = extract(ref)
        out = render(sid, T, k, allB, splits, gates, tpl)
        if out != ref:
            i = next((i for i, (x, y) in enumerate(zip(out, ref)) if x != y), min(len(out), len(ref)))
            raise AssertionError("%s differs at char %d (line %d): %r vs %r" % (sid, i, ref[:i].count("\n") + 1, out[i:i + 80], ref[i:i + 80]))
        ok += 1
    assert ok
    print("grayboy_gen demo ok (%d merged files regenerated byte for byte)" % ok)


if __name__ == "__main__":
    if sys.argv[1:] == ["--demo"]: demo()
    else: print(__doc__, file=sys.stderr); sys.exit(1)
