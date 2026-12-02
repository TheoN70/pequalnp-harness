#!/usr/bin/env python3
"""size_dispatch.py: route a circuit-size unit by its STATEMENT shape (owner 2026-11-30, through the Orchestrator), not its title.
  python3 -I size_dispatch.py <lease.json>         one line:  ROUTE <route> n=<n> table=<T|-> bound=<kind> k=<k|-> basis=<b> extra=<..>
  python3 -I size_dispatch.py --demo               the shapes of merged / leased units of every family below
Routes (autosolve.sh maps each to its branch; "unknown" = rc 3, the parsed shape still printed):
  value       HasCircuitSize n f VALUE ∧ ∀ t, HasCircuitSize n f t → VALUE ≤ t, f a table      sol_fit --value / value6_gen / cole_gen (n = 6), value7 (n = 7)
  table2      (table2-7 at n = 7: table2_7_gen.py) ∀ s, HasCircuitSize 6 f s → ∃ C, Monotone2 C ∧ C.size ≤ s ∧ ...                  sol_fit.py (M 5-13) / dek_fit.py (M = 14)
  lower       ¬ HasCircuitSize n f k / ∀ t, HasCircuitSize n f t → k ≤ t                        lrat/lower.sh (n <= 4), cole_gen (n = 6, 7)
  upper       HasCircuitSize n f k (f a table or an x i && || ! formula)                        autosolve.py + circuit2lean.py
  two-lit     ∃ C, FanInTwo|Monotone2 C ∧ C.size ≤ k ∧ ∀ i j : Fin n, ... testBit (n*min+max)   autosolve.py (circsat / livetl)
  rep         ∃ C, ... Represents (fun i j => testBit T (m*i+j)) C ..., or RepSizeAtMost         autosolve.py (liverep / lsr / circsat)
  rep-no      ¬ (the rep shape)                                                                   side_refute.py / rep_lower_gen.py / rep46_lower_gen.py
  twonot      ∀ C, FanInTwo C → C computes table T → k ≤ notCount C (k = 2)                       twonot_gen.py (Markov chain + MarkedInversionRank)
  onenot      ∀ gates o, (AND/OR/NOT, ≤ 2 inputs) ... one NOT ... (and its ¬)                     onenot_sol_gen / onenot16_gen
basis: andor (Monotone2 / AND/OR only), andornot (FanInTwo / HasCircuitSize); extra: conjuncts beyond size and function
(ReadsBack, ...), each proved `by decide` where the route allows it. Exit 0 a route, 3 unknown.
"""
import json, re, sys

FN_TB = r"\(fun x : Fin (\d+) → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\)"
FN_SUM = r"\(fun x : Fin (\d+) → Bool => Nat\.testBit \(?([0-9 *^+]+?)\)? \(∑ i : Fin \d+, if x i then 2 \^ \(i : ℕ\) else 0\)\)"
HCS = r"(?:PEqualNP\.MetaComplexity\.)?HasCircuitSize \d+ "

def num(e):   # "A * B ^ C + D" (Table 2 titles) or a plain number
    if not re.fullmatch(r"[0-9 *^+]+", e): return None
    v = 0
    for term in e.split("+"):
        p = 1
        for f in term.split("*"):
            b = f.split("^"); x = int(b[0])
            for y in b[1:]: x = x ** int(y)
            p *= x
        v += p
    return v

def flat(g): return re.sub(r"\s+", " ", (g.get("statement") or g.get("template") or "")).strip()

def neg(st):
    m = re.fullmatch(r"¬ ?\((.*)\)", st) or re.fullmatch(r"¬ ?(\S.*)", st)
    return (True, m[1].strip()) if m else (False, st)

def extras(st):
    out = []
    for name in ("NestedCover.ReadsBack", "Monotone2", "FanInTwo"):
        if name in st and name not in ("Monotone2", "FanInTwo"): out.append(name.split(".")[-1])
    return out

def route(g):
    st = flat(g); isneg, body = neg(st)
    basis = "andor" if "Monotone2" in body else "andornot"
    ex = ",".join(extras(body)) or "-"
    def R(r, n="-", T="-", bound="-", k="-", b=basis): return dict(route=r, n=n, table=T, bound=bound, k=k, basis=b, extra=ex)
    # value on the one-a-side promise (value_promise_gen.py): ∃ C ... C.size ≤ VALUE ∧ Represents ... ∧ ∀ C ... → VALUE ≤ C.size
    m = re.match(r"\(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, .*C\.size ≤ @@VALUE@@ ∧ (?:PEqualNP\.Represents\.)?Represents \(fun (?:\(i : Fin (\d+)\) \(j : Fin (\d+)\)|\(?i j : Fin (\d+)\)?) => Nat\.testBit (\d+) .*@@VALUE@@ ≤ C\.size\)$", body)
    if m and not isneg:
        n1, n2 = (m[1], m[2]) if m[1] else (m[3], m[3])
        # "at most one NOT" (koolkao's #135831 shape: `notCount C ≤ 1` on both sides): rep_value_gen's notcount mode (Harness2 2026-12-02)
        return R("value-rep-not" if "NotBracket.notCount C ≤ 1" in body else "value-rep", "%sx%s" % (n1, n2), int(m[4]), "value")
    # value: k is chosen by the prover
    m = re.fullmatch(HCS + FN_TB + r" @@VALUE@@ ∧ ∀ t : ℕ, " + HCS + FN_TB + r" t → @@VALUE@@ ≤ t", body)
    if m and m[1] == m[3] and m[2] == m[4] and not isneg: return R("value", int(m[1]), int(m[2]), "value", b="andornot")
    # Table 2: every AND/OR/NOT circuit has an AND/OR one no larger
    m = re.match(r"∀ s : ℕ, " + HCS + FN_SUM + r" s → ∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ C\.size ≤ s", body)
    if m: return R(("table2" if m[1] != "7" else "table2-7") + ("-no" if isneg else ""), int(m[1]), num(m[2]), "andor-no-larger", b="andor")
    # lower: ∀ t, HasCircuitSize n f t → k ≤ t, or ¬ HasCircuitSize n f k
    m = re.fullmatch(r"∀ t : ℕ, " + HCS + FN_TB + r" t → (\d+) ≤ t", body)
    if m and not isneg: return R("lower", int(m[1]), int(m[2]), "ge", int(m[3]))
    m = re.fullmatch(HCS + FN_TB + r" (\d+)", body)
    if m: return R("lower" if isneg else "upper", int(m[1]), int(m[2]), "lt" if isneg else "le", int(m[3]) + (1 if isneg else 0))
    m = re.fullmatch(r"(?:PEqualNP\.MetaComplexity\.)?HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => .*\) (\d+)", body)
    if m and not isneg and "x " in body: return R("upper", int(m[1]), "formula", "le", int(m[2]))
    # two-lit: ∀ i j : Fin n, C.eval (i, j on) = (M : ℕ).testBit (n * min + max)
    m = re.search(r"C\.size ≤ (\d+) ∧ ∀ i j : Fin (\d+), .*?\((\d+) : ℕ\)\.testBit", body)
    if m and body.startswith("∃ C"): return R("two-lit-no" if isneg else "two-lit", int(m[2]), int(m[3]), "le", int(m[1]))
    # one-a-side Represents / RepSizeAtMost
    m = re.search(r"RepSizeAtMost \(fun \(u : Fin (\d+)\) \(v : Fin (\d+)\) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) (\d+)", body)
    if m: return R("rep-no" if isneg else "rep", "%sx%s" % (m[1], m[2]), int(m[3]), "le", int(m[5]), "andor")
    m = re.search(r"C\.size ≤ (\d+) ∧ (?:PEqualNP\.Represents\.)?Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) ", body) \
        or re.search(r"C\.size ≤ (\d+) ∧ .*?Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) ", body)
    if m and body.startswith("∃ C"): return R("rep-no" if isneg else "rep", "%sx%s" % (m[2], m[3]), int(m[4]), "le", int(m[1]))
    # the 0/1 points of a relation's hull modulo k are (not) exactly the relation (hull_gen.py, L-lib, 2026-12-01)
    m = re.search(r" (?:hull (\d+) rel = rel|rel = hull (\d+) rel)$", body)   # lets in any order (two wordings, 2026-12-01)
    nn = re.search(r"let rel : Finset \(Fin (\d+) → Bool\) :=", body)
    if m and nn and "let hull :" in body and "let InHull :" in body:
        return R("hull-no" if isneg else "hull", int(nn[1]), "-", "mod-%s" % (m[1] or m[2]), b="-")
    # "n-input table T requires at least k NOT gates": ∀ C, FanInTwo C → C computes T → k ≤ notCount C (twonot_gen.py, k = 2, 2026-12-03)
    m = re.fullmatch(r"∀ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C → \(∀ x : Fin (\d+) → Bool, C\.eval \(List\.ofFn x\) = \((\d+) : Nat\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) → (\d+) ≤ PEqualNP\.NotBracket\.notCount C", body)
    if m and not isneg: return R("twonot", int(m[1]), int(m[2]), "nots-ge", int(m[3]))
    # at most one / two NOT gates save nothing on an n-input monotone truth table (notsave_gen.py; checked before onenot,
    # whose test this statement also passes)
    m = re.match(r"\(?∀ \(gates : List PEqualNP\.CircuitLowerBounds\.Gate\) \(o : ℕ\), .*GateOp\.not .*Nat\.testBit (\d+) \(∑ i : Fin (\d+), .*gates'\.length ≤ gates\.length", body)
    if m and not isneg: return R("notsave", int(m[2]), int(m[1]), "nots-%d" % (body.count("GateOp.not →") - 1), b="andornot")
    # one NOT gate saves nothing on edges (and its negation)
    if body.startswith("∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ)") and "GateOp.not" in body:
        return R("onenot-no" if isneg else "onenot", bound="one-not")
    return R("unknown")

def line(d): return "ROUTE %(route)s n=%(n)s table=%(table)s bound=%(bound)s k=%(k)s basis=%(basis)s extra=%(extra)s" % d

DEMO = [   # (expected route, statement)
    ("hull-no", '¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0 let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x => ∃ c : (Fin 3 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i) let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R => @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ let rel : Finset (Fin 3 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1)) rel = hull 2 rel)'),
    ("hull", 'let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0 let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x => ∃ c : (Fin 3 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i) let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R => @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ let rel : Finset (Fin 3 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1)) rel = hull 2 rel'),
    ("hull-no", '¬ (let rel : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔ (1 : Nat) = 1)) let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0 let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x => ∃ c : (Fin 6 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i) let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R => @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ hull 2 rel = rel)'),
    ("hull", 'let rel : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔ (1 : Nat) = 1)) let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0 let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x => ∃ c : (Fin 6 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i) let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R => @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ hull 2 rel = rel'),
    ("value", "PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206361200768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) @@VALUE@@ ∧\n  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206361200768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → @@VALUE@@ ≤ t"),
    ("table2-7", "∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311916375787268083700097033990675417224 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311916375787268083700097033990675417224 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)"),
    ("table2", "∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (12 * 2 ^ 32 + 5) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = true"),
    ("lower", "¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (27030 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6"),
    ("upper", "PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)) 4"),
    ("two-lit", "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k => decide (k = i ∨ k = j)) = (203 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)"),
    ("rep-no", "¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => (12345 : ℕ).testBit (5 * u.val + v.val)) 9)"),
    ("rep", "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1234567 (5 * i.val + j.val)) C"),
    ("notsave", "∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 61152 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 61152 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0)"),
    ("notsave", "(∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 2827520128 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 2827520128 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0))"),
    ("value-rep", "(∃ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.FanInTwo C ∧\n  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧\n  C.size ≤ @@VALUE@@ ∧\n  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862817 (5 * i.val + j.val)) C) ∧\n(∀ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.FanInTwo C →\n  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →\n  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862817 (5 * i.val + j.val)) C →\n  @@VALUE@@ ≤ C.size)"),
    ("value-rep-not", "(∃ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.FanInTwo C ∧\n  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧\n  PEqualNP.NotBracket.notCount C ≤ 1 ∧\n  C.size ≤ @@VALUE@@ ∧\n  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8766341954 (6 * i.val + j.val)) C) ∧\n(∀ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.FanInTwo C →\n  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →\n  PEqualNP.NotBracket.notCount C ≤ 1 →\n  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8766341954 (6 * i.val + j.val)) C →\n  @@VALUE@@ ≤ C.size)"),
    ("twonot", "∀ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.FanInTwo C →\n  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =\n    (12514939328135167747 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →\n  2 ≤ PEqualNP.NotBracket.notCount C"),
    ("unknown", "∃ n : ℕ, n = n"),
]

def main(a):
    if a == ["--demo"]:
        ok = True
        for want, st in DEMO:
            d = route({"statement": st}); good = d["route"] == want; ok &= good
            print("ok " if good else "BAD", line(d))
        print("size_dispatch demo", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
    g = json.load(open(a[0]))["gap"]
    d = route(g); print(line(d)); sys.exit(3 if d["route"] == "unknown" else 0)

if __name__ == "__main__":
    main(sys.argv[1:])
