#!/usr/bin/env python3
"""notsave_gen.py: Lean proof of "At most one NOT gate saves nothing on the four-input monotone function with truth table T"
and "At most two NOT gates save nothing on the five-input monotone function with truth table T" (reserved families,
2026-12-01). Statement: every fan-in-two AND/OR/NOT circuit for T with at most one (two) NOT gate(s) has an AND/OR circuit
no longer.

usage: python3 -I notsave_gen.py <lease.json> <out.lean> [--witness JSON]   |   --demo

Four inputs: grayboywilliams's open PRs #124078 / #124081 / #124084 (L-meta-115660 / 115666 / 115667), copied in
templates/notsave4_115660.lean: the kernel's `search (M-1) 1 base = false` (AND/OR plus one NOT over BitVec 16 truth
tables) rules out every circuit of < M gates with at most one NOT, and an M-gate AND/OR witness closes it. Only data
changes: T, the witness and its output wire, M. M and the witness come from `live` mode 0 on the table lifted to 6
inputs, varmask 0x0f (live reads every input of its mask: 0x3f would force x4, x5 in and overcount).
Five inputs: Jonathan M Zigler's merged L-meta-79734 (#80635, read from upstream/main), willakone's sol13 engine
(L_meta_49521) run on the table lifted to 6 inputs, T6 = T | T << 32 (x5 unread), then l5C lifts any 5-input circuit to
6 inputs: every AND/OR/NOT circuit has >= M gates (the NOT count is never used). Data only: sol_gen's instance of T6,
12 cut masks (spacers never cut, an "x_j := 1" cut drops all 64 rows), f / EF, both witnesses, roots t = 0..3 at M - 1,
root_hi [4..M-1], rt empty (filter M + 1). --demo rebuilds 79734 byte for byte. Measured 2026-12-01 on reserved tables,
M = 6..10: 248-250 KB, local compile 75-141 s, 3.5-4.6 GB. Four inputs M = 1..3: ~13 KB, 5 s, 2.9 GB.
Five inputs at M = 4 / 5: the same file with fewer roots (M = 5: root_hi [4]; M = 4: no root_hi), 63-68 s, 3.5 GB.
Four inputs at M >= 4 (2026-12-01, grayboy's search passed 6 GB at M = 5): the five-input file for T | T << 16 (x4 unread)
plus 79734's lift copied one arity down (l4C, target4_lift, lowerV4) and the 4-input theorem: M = 5 / 7 compile in
58-60 s, 3.5 GB, ~252 KB; `autosolve --dry` M = 5 71 s.
Exit 0 written, 2 no witness / over 512 KiB, 3 not this family or M outside the measured range (n = 4: 1..10, n = 5: 4..10).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
TPL4 = os.path.join(HERE, "templates", "notsave4_115660.lean")
TITLE = re.compile(r"^At most (one|two) NOT gates? saves? nothing on the (four|five)-input monotone function with truth table (\d+)")


def witness(T, n, hi=14):
    """least AND/OR circuit of the n-input table T: (M, [(op, a, b)]) with wires 0..n-1 inputs, n+j gate j"""
    t6 = sum(((T >> (r & ((1 << n) - 1))) & 1) << r for r in range(64))
    # only the inputs T depends on: live reads every input of its mask (60138 = 0xeaea ignores x3: 4 gates with it, 3 without)
    vm = sum(1 << i for i in range(n) if any((T >> r & 1) != (T >> (r | 1 << i) & 1) for r in range(1 << n)))
    o = subprocess.run([os.path.join(HERE, "live"), "%016x" % t6, "0x%x" % vm, "0", "0", "0", str(hi), "26"],
                       capture_output=True, text=True, timeout=int(os.environ.get("NOTSAVE_LIVE_S", "120"))).stdout
    m = re.search(r"N=(\d+) FOUND", o)
    if not m: return None, None
    wires = {sum(1 << a for a in range(64) if a >> i & 1): i for i in range(6)}
    gates = []
    for op, a, b, c in re.findall(r"(and|or) ([0-9a-f]{16}) ([0-9a-f]{16}) -> ([0-9a-f]{16})", o):
        x, y = wires[int(a, 16)], wires[int(b, 16)]
        assert x < n or x >= 6 and y < n or y >= 6, "live read an input outside the mask"
        gates.append((op, x if x < n else x - 6 + n, y if y < n else y - 6 + n)); wires[int(c, 16)] = 6 + len(gates) - 1
    # ponytail: M = the printed circuit; live's N is not the gate count on tiny masks (61166 = x0 | x1: N=0, 1 gate)
    return len(gates), gates


def check(T, n, gates):
    """the circuit computes T on every row (key = sum x_i 2^i, as the statement)"""
    for r in range(1 << n):
        w = [r >> i & 1 for i in range(n)]
        for op, a, b in gates: w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
        if w[-1] != T >> r & 1: return False
    return True


def build4(gid, T, stmt, M, gates):
    ident = gid.replace("-", "_")
    s = open(TPL4, encoding="utf-8").read()
    def sub(old, new, cnt=1):
        nonlocal s
        assert s.count(old) == cnt, (old, s.count(old)); s = s.replace(old, new)
    sub("lemma certificate : search 2 1 base = false", "lemma certificate : search %d 1 base = false" % (M - 1))
    sub("  have hs : 3 ≤ gates.length := by", "  have hs : %d ≤ gates.length := by" % M)
    sub("exact contradiction_of_small gates o 2 hv", "exact contradiction_of_small gates o %d hv" % (M - 1))
    sub("def witness : List Gate := [⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩]",
        "def witness : List Gate := [%s]" % ", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates))
    sub("def output : ℕ := 6", "def output : ℕ := %d" % (4 + len(gates) - 1))
    sub("  rcases hg with rfl | rfl | rfl <;> simp", "  rcases hg with %s <;> simp" % " | ".join(["rfl"] * len(gates)))
    a = s.index("theorem PEqualNP.Outside.L_meta_115660 : ") + len("theorem PEqualNP.Outside.L_meta_115660 : ")
    s = s[:a] + stmt.strip() + s[s.index(" := by\n", a):]
    s = re.sub(r"\b61152\b", str(T), s.replace("L_meta_115660", ident))
    return s


TID5 = "L_meta_79734"   # Jonathan M Zigler's merged L-meta-79734 (#80635): sol13's engine on the table lifted to 6 inputs + l5C


def big79(x):
    """79734's big-number notation: Nat.lor (Nat.shiftLeft (<higher limbs>) 64) <low limb>, hex limbs"""
    limbs = []
    while True:
        limbs.append(x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    e = "0x%x" % limbs[-1]
    for l in reversed(limbs[:-1]): e = "Nat.lor (Nat.shiftLeft (%s) 64) 0x%x" % (e, l)
    return e


def build5(gid, T, stmt, gates, clone, w6=None):
    """79734 with the instance of T6 = T | T << 32 (x5 unread), M-dependent roots, both witnesses, both tables"""
    sys.path.insert(0, HERE)
    from sol_gen import instance
    from sol13_gen import cut_masks
    M, T6, sid = len(gates), T | T << 32, gid.replace("-", "_")
    I = instance(T6)
    s = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % TID5],
                       capture_output=True, text=True, check=True).stdout.replace(TID5, sid)
    def sub(pat, new, cnt=1):
        nonlocal s
        assert len(re.findall(pat, s, re.M)) == cnt, (pat, len(re.findall(pat, s, re.M)))
        s = re.sub(pat, lambda _: new, s, flags=re.M)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 9: I["TG"], **{3 + i: I["raw"][i] for i in range(6)},
         **{10 + i: (c | (2 ** 64 - 1 if i >= 6 else 0)) & ~(I["HX"] | I["HY"]) for i, c in enumerate(cut_masks(I))}}
    # 79734: spacers never cut (as value7_gen); an "x_j := 1" cut drops every one of the 64 row coordinates
    for k, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % k, "def bigNat_%d : Nat := %s" % (k, big79(v)))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % I["segX"])
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % I["segY"])
    term = lambda m, v, op: (lambda vs: vs[0] if len(vs) == 1 else "(%s)" % (" %s " % op).join(vs))([v % i for i in range(6) if m >> i & 1])
    sub(r"^def f \(x : Fin 6 → Bool\) : Bool := .*$", "def f (x : Fin 6 → Bool) : Bool := " + " || ".join(term(m, "x %d", "&&") for m in I["mins"]))
    def lfold(xs, op):
        e = xs[0]
        for x in xs[1:]: e = "(%s %s %s)" % (e, op, x)
        return e
    ef = lfold([lfold(["rawP.getD %d 0" % i for i in range(6) if m >> i & 1], "&&&") for m in I["mins"]], "|||")
    sub(r"^def EF : ℕ := .*$", "def EF : ℕ := " + ef)
    sub(r"Nat\.testBit \(\d+\) \(∑ i : Fin 6,", "Nat.testBit (%d) (∑ i : Fin 6," % T6)
    w6 = w6 or [(op, a + (a >= 5), b + (b >= 5)) for op, a, b in gates]   # 6-input witness: x5 unread
    lines = s.split("\n"); wl = [i for i, l in enumerate(lines) if re.match(r"^  ⟨\[⟨\..*\], \d+⟩$", l)]
    assert len(wl) == 2, wl
    lines[wl[0]] = "  ⟨[%s], %d⟩" % (", ".join("⟨.%s, [%d, %d]⟩" % g for g in w6), 6 + M - 1)
    lines[wl[1]] = "  ⟨[%s], %d⟩" % (", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates), 5 + M - 1)
    s = "\n".join(lines)
    sub(r"decide \(7 ≤ e\.2\)", "decide (%d ≤ e.2)" % (M + 1))
    for t in range(4): sub(r"^theorem root_%d : chk \[\] rt 0 5 %d FF 1" % (t, t), "theorem root_%d : chk [] rt 0 %d %d FF 1" % (t, M - 1, t))
    hs = list(range(4, M))
    sub(r"^theorem root_hi : okT \[\] rt 0 6 \[4, 5\]", "theorem root_hi : okT [] rt 0 %d [%s]" % (M, ", ".join(map(str, hs))))
    sub(r"^lemma iroot : Imp \[\] 0 6 ", "lemma iroot : Imp [] 0 %d " % M)
    if M >= 6: sub(r"^  obtain ⟨h4, h5⟩ := h$", "  obtain ⟨%s⟩ := h" % ", ".join("h%d" % i for i in hs))
    elif M == 5: sub(r"^  obtain ⟨h4, h5⟩ := h$", "  have h4 := h")   # one root above 3: h is the fact itself
    else:   # M = 4: the four roots cover t < 4, no root_hi
        sub(r"^set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem root_hi : .*\n", "")
        sub(r"^  have h := root_hi\n  simp only \[okT, .*\] at h\n  obtain ⟨h4, h5⟩ := h\n", "")
        sub(r"^  · exact one root_3$", "  · exact one root_3)")
    sub(r"^  · exact one h4\n  · exact one h5\)\n", "".join("  · exact one h%d\n" % i for i in hs)[:-1] + ")\n" if hs else "")
    sub(r"have hws : witness\.size = 6 := rfl", "have hws : witness.size = %d := rfl" % M)
    sub(r"have hge : 6 ≤ gates\.length", "have hge : %d ≤ gates.length" % M)
    sub(r"\(h : HasCircuitSize 5 target5 t\) : 6 ≤ t", "(h : HasCircuitSize 5 target5 t) : %d ≤ t" % M)
    sub(r"have hge : 6 ≤ \(l5C C\)", "have hge : %d ≤ (l5C C)" % M)
    sub(r"theorem wit5_size : wit5\.gates\.length = 6 := rfl", "theorem wit5_size : wit5.gates.length = %d := rfl" % M)
    s = re.sub(r"\b4278124200\b", str(T), s)
    h = "theorem PEqualNP.Outside.%s : " % sid; a = s.index(h) + len(h)
    return s[:a] + stmt.strip() + s[s.index(" := by\n", a):]


def build4lift(gid, T, stmt, gates, clone):
    """four inputs, M >= 4 (grayboy's kernel search does not scale): the five-input file for T5 = T | T << 16 (x4 unread),
    then 79734's 5 -> 6 lift copied one arity down (l4C: a 4-input circuit read as a 5-input one) and the 4-input theorem"""
    M, sid = len(gates), gid.replace("-", "_")
    T5, g5 = T | T << 16, [(op, a + (a >= 4), b + (b >= 4)) for op, a, b in gates]
    s = build5(gid, T5, "True", g5, clone)
    a, b = s.index("def l5r "), s.index("def target5 ")
    lift = s[a:b].replace("l5", "l4").replace("l4ofFn6", "l4ofFn5")
    lift = re.sub(r"\b5\b", "4", lift); lift = re.sub(r"\b6\b", "5", lift)
    ns = "PEqualNP.Outside.%s" % sid
    so = "set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n"
    tail = (lift +
        "def target4 : (Fin 4 → Bool) → Bool := fun x : Fin 4 → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)\n\n" % T +
        so + "theorem target4_lift : ∀ y : Fin 5 → Bool, target5 y = target4 (fun i => y i.castSucc) := by\n  decide +kernel\n\n"
        "def wit4 : Circuit :=\n  ⟨[%s], %d⟩\n\n" % (", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates), 4 + M - 1) +
        so + "theorem wit4_eval : ∀ x : Fin 4 → Bool, wit4.eval (List.ofFn x) = target4 x := by\n  decide +kernel\n\n"
        "theorem lowerV4 (t : ℕ) (h : HasCircuitSize 4 target4 t) : %d ≤ t := by\n" % M +
        "  obtain ⟨C, fits, size, computes⟩ := h\n  obtain ⟨fits', size', ev'⟩ := l4all C fits\n"
        "  exact lowerV t ⟨l4C C, fits', by rw [size']; exact size, fun y => by rw [ev' y, computes, target4_lift]⟩\n\n"
        "theorem wit4_ops : ∀ g ∈ wit4.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by\n  simp [wit4]\n\n"
        "theorem wit4_size : wit4.gates.length = %d := rfl\n\n" % M +
        so + "theorem fn_eq4 : ∀ x : Fin 4 → Bool, Nat.testBit %d (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0) = target4 x := by\n  decide +kernel\n\n" % T)
    e = s.index("end sixin\n")
    s = s[:e] + tail + s[e:s.index("theorem %s : " % ns)]
    return s + ("theorem %s : %s := by\n" % (ns, stmt.strip()) +
        "  intro gates o hops _ hcomp\n"
        "  have fan : PEqualNP.MetaComplexity.FanInTwo ⟨gates, o⟩ := by\n    intro g hg\n    obtain ⟨h1, h2⟩ := hops g hg\n"
        "    refine ⟨?_, h2⟩\n    rcases h1 with h | h | h <;> simp [h]\n"
        "  have comp : ∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = %s.target4 x :=\n" % ns +
        "    fun x => (hcomp x).trans (%s.fn_eq4 x)\n" % ns +
        "  have hk := %s.lowerV4 gates.length ⟨⟨gates, o⟩, fan, le_refl _, comp⟩\n" % ns +
        "  refine ⟨%s.wit4.gates, %s.wit4.output, %s.wit4_ops, ?_, fun x => ?_⟩\n" % (ns, ns, ns) +
        "  · rw [%s.wit4_size]\n    exact hk\n" % ns +
        "  · exact (%s.wit4_eval x).trans (%s.fn_eq4 x).symm\n" % (ns, ns))


def main():
    leasep, outp = sys.argv[1:3]
    g = json.load(open(leasep))["gap"]
    m = TITLE.match(g.get("title") or "")
    if not m: print("not a NOT-saves-nothing unit", file=sys.stderr); sys.exit(3)
    n, T, stmt = 5 if m[2] == "five" else 4, int(m[3]), g["statement"]
    if g.get("imports") != ["PEqualNP.Defs"] or "Nat.testBit %d " % T not in stmt or "i = j" not in stmt:
        print("statement shape not the template's", file=sys.stderr); sys.exit(3)
    if "--witness" in sys.argv: gates = [tuple(x) for x in json.load(open(sys.argv[sys.argv.index("--witness") + 1]))]; M = len(gates)
    else: M, gates = witness(T, n)
    if not gates or not check(T, n, gates): print("no AND/OR witness", file=sys.stderr); sys.exit(2)
    lo, hi = (1, int(os.environ.get("NOTSAVE4_MAX", "10"))) if n == 4 else (4, int(os.environ.get("NOTSAVE5_MAX", "10")))
    if not lo <= M <= hi:   # n = 4, M = 5: the kernel search passed 6 GB in 5 min; n = 5, M < 6: 79734's four roots need M >= 6
        print("n = %d, M = %d outside the measured range %d..%d" % (n, M, lo, hi), file=sys.stderr); sys.exit(3)
    clone = sys.argv[sys.argv.index("--clone") + 1] if "--clone" in sys.argv else os.path.join(HERE, "..", "..", "pequalnp-proofs")
    src = (build4 if M <= 3 else build4lift)(*((g["id"], T, stmt, M, gates) if M <= 3 else (g["id"], T, stmt, gates, clone))) if n == 4 \
        else build5(g["id"], T, stmt, gates, clone)
    if len(src.encode()) > 512 * 1024: print("over 512 KiB", file=sys.stderr); sys.exit(2)
    open(outp, "w", encoding="utf-8").write(src)
    print("wrote %s: n=%d M=%d %d bytes module=%s" % (outp, n, M, len(src.encode()), g["module"]))


def demo():
    """regenerate grayboy's 115660 / 115666 byte for byte from their tables (witness as in the PRs)"""
    import tempfile
    tpl = open(TPL4, encoding="utf-8").read()
    h = "theorem PEqualNP.Outside.L_meta_115660 : "; a = tpl.index(h) + len(h); stmt = tpl[a:tpl.index(" := by\n", a)]
    assert build4("L-meta-115660", 61152, stmt, 3, [("or", 0, 1), ("or", 2, 3), ("and", 4, 5)]) == tpl
    M, gates = witness(61152, 4)
    assert M == 3 and check(61152, 4, gates), (M, gates)
    assert witness(65534, 4)[0] == 3 and witness(60138, 4)[0] == 2   # x0|x1|x2|x3; 0xeaea = x0 | x1 & x2 (4 with x3 forced in)
    s = build4("L-meta-115666", 65262, stmt.replace("61152", "65262"), 3, [("or", 0, 1), ("and", 2, 3), ("or", 4, 5)])
    assert "def goal : W := 65262" in s and "namespace PEqualNP.Outside.L_meta_115666_aux" in s and "61152" not in s
    with tempfile.TemporaryDirectory() as d:
        json.dump({"gap": {"id": "L-meta-1", "title": "At most two NOT gates save nothing on the five-input monotone function with truth table 7",
                           "statement": "x", "module": "m", "imports": ["PEqualNP.Defs"]}}, open(d + "/l.json", "w"))
        assert subprocess.run([sys.executable, "-I", __file__, d + "/l.json", d + "/o.lean"], capture_output=True).returncode == 3
    clone = os.path.join(HERE, "..", "..", "pequalnp-proofs")
    src = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % TID5], capture_output=True, text=True).stdout
    if src:   # five inputs: the merged file itself, from its table and its two witnesses
        w = [[(op, int(a), int(b)) for op, a, b in re.findall(r"⟨\.(and|or), \[(\d+), (\d+)\]⟩", l)] for l in re.findall(r"^  ⟨\[(.*)\], \d+⟩$", src, re.M)]
        h = "theorem PEqualNP.Outside.%s : " % TID5; a = src.index(h) + len(h)
        assert build5("L-meta-79734", 4278124200, src[a:src.index(" := by\n", a)], w[1], clone, w6=w[0]) == src
        assert witness(4278124200, 5)[0] == 6
        s4 = build4lift("L-meta-990402", 60136, stmt.replace("61152", "60136"), witness(60136, 4)[1], clone)   # M = 5: the lift
        assert "theorem lowerV4 (t : ℕ) (h : HasCircuitSize 4 target4 t) : 5 ≤ t" in s4 and "theorem root_hi : okT [] rt 0 5 [4]" in s4
        assert "l5" not in s4[s4.index("def l4r "):s4.index("def target4 ")] and s4.count("theorem PEqualNP.Outside.") == 1
        s5 = build5("L-meta-1", 2827520136, "True", witness(2827520136, 5)[1], clone)   # M = 4: no root_hi
        assert "root_hi" not in s5 and "  · exact one root_3)\n" in s5
    else: print("no shared clone: five-input check skipped")
    print("notsave_gen demo ok")


if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main()
