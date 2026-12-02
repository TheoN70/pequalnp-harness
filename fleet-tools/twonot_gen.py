#!/usr/bin/env python3
"""twonot_gen.py <lease.json> <out.lean>  |  --is-true T  |  --demo

Family "Six-input table T requires at least two NOT gates" (L-meta, ~31 pts, 2026-12-03):
  ∀ C, FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x)) → 2 ≤ notCount C.
Markov: a circuit with at most one NOT computes f iff no chain a ≤ b ≤ c ≤ d has f = 1, 0, 1, 0 (two falls).
Proof: such a chain as witness + MarkedInversionRank.circuit_rank (the NOT-driver rank h is monotone,
< 2^notCount, and strictly rises at a fall), run on the circuit relabelled by PermInputs.relabel
(gate wires shifted by 2, so it reads x ++ [false,true] as circuit_rank wants). No merged sibling:
own proof (Harness4). Exit 0 written, 3 not this family, 4 false (no two-fall chain: one NOT suffices).
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from gen_common import load_lease, precheck, match, write, die, FALSE, OTHER

N = 6
STMT = ("∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → "
        "(∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = ({T} : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) → "
        "2 ≤ PEqualNP.NotBracket.notCount C")
IMPORTS = ["PEqualNP.Defs", "PEqualNP.Library.Helpers.MarkedInversionRank",
           "PEqualNP.MetaComplexity.Helpers.PermInputs"]


def chain(T):
    """(a, b, c, d) table indices with a ⊆ b ⊆ c ⊆ d, f = 1, 0, 1, 0; None when there is none."""
    f = lambda x: T >> x & 1
    sub = lambda x, y: x & ~y == 0
    for b in range(1 << N):
        if f(b): continue
        a = next((a for a in range(1 << N) if f(a) and sub(a, b)), None)
        if a is None: continue
        for c in range(1 << N):
            if f(c) and sub(b, c):
                d = next((d for d in range(1 << N) if not f(d) and sub(c, d)), None)
                if d is not None: return a, b, c, d
    return None


def vec(x):
    return "![%s]" % ", ".join("true" if x >> i & 1 else "false" for i in range(N))


LEAN = """import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

/-! Two falls along a chain need two NOT gates (Markov), via `MarkedInversionRank.circuit_rank`
on the circuit relabelled by `PermInputs.relabel` (gate wires shifted past the two constants). -/

namespace PEqualNP.Outside.SID_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

theorem two_falls (C : Circuit) (fan : FanInTwo C) (f : (Fin 6 → Bool) → Bool)
    (hC : ∀ x, C.eval (List.ofFn x) = f x) (a b c d : Fin 6 → Bool)
    (hab : ∀ i, a i ≤ b i) (hbc : ∀ i, b i ≤ c i) (hcd : ∀ i, c i ≤ d i)
    (fa : f a = true) (fb : f b = false) (fc : f c = true) (fd : f d = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  let π : Fin 6 → Fin 8 := Fin.castLE (by omega)
  let C' := relabel 6 8 π C
  have fan' : FanInTwo C' := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩
  have cnt : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    simp only [C', relabel, List.filter_map, List.length_map]
    rfl
  have rel (x : Fin 6 → Bool) : Rel 6 8 π (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      simp only [π, Fin.val_castLE]
      try exact List.getD_append _ _ _ _ (by simpa using hw)
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp <;> omega), List.getD_eq_default _ _ (by simp <;> omega)]
  have val (x : Fin 6 → Bool) :
      (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false = f x :=
    ((rel_fold 6 8 π C.gates _ _ (rel x)).2.2 C.output).trans (hC x)
  obtain ⟨h, mono, cap, ord⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' fan'
  have rise (x y : Fin 6 → Bool) (xy : x ≤ y) (fx : f x = true) (fy : f y = false) : h x < h y := by
    rcases (mono xy).lt_or_eq with lt | eq
    · exact lt
    · have := ord x y xy eq C'.output (by rw [val]; exact fx)
      rw [val, fy] at this
      exact absurd this (by decide)
  have h1 := rise a b hab fa fb
  have h2 := rise c d hcd fc fd
  have h3 := mono (show b ≤ c from hbc)
  have h4 := cap d
  rw [cnt] at h4
  by_contra hk
  have hk' : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hk'
  omega

end PEqualNP.Outside.SID_aux

theorem PEqualNP.Outside.SID :
    STATEMENT := by
  intro C fan hC
  exact PEqualNP.Outside.SID_aux.two_falls C fan _ hC VA VB VC VD
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""


def render(sid, statement, T):
    w = chain(T)
    if w is None: die(FALSE, "no chain with two falls: one NOT suffices (unit false)")
    src = LEAN.replace("SID", sid).replace("STATEMENT", statement)
    for k, x in zip(("VA", "VB", "VC", "VD"), w): src = src.replace(k, vec(x))
    return src


def norm(s): return re.sub(r"\s+", " ", s).strip()


def main(lease, out):
    g = load_lease(lease)
    T = int(match(g.statement, r"\((\d+) : Nat\)\.testBit")[1])
    precheck(norm(g.statement) == STMT.replace("{T}", str(T)) and list(g.imports) == IMPORTS)
    write(out, render(g.sid, g.statement, T))
    w = chain(T)
    print("wrote %s T=%d chain=%s" % (out, T, w))
    # every kernel fact of the file, re-checked from the written vectors (the order facts and the four table bits)
    v = [sum(1 << i for i, t in enumerate(re.findall(r"true|false", x)) if t == "true") for x in map(vec, w)]
    if v == list(w) and all(p & ~q == 0 for p, q in zip(v, v[1:])) and [T >> p & 1 for p in v] == [1, 0, 1, 0]: print("NATIVE-OK")


def demo():
    from itertools import product
    # brute-force Markov falls on random tables: chain() finds a 2-fall chain iff the DP max falls >= 2
    import random
    rnd = random.Random(1)
    for _ in range(300):
        T = rnd.getrandbits(64) if rnd.random() < .5 else rnd.getrandbits(64) & rnd.getrandbits(64) & rnd.getrandbits(64)
        best = [0] * 64  # best[x] = most falls on a chain ending at x
        for x in range(64):
            best[x] = max([best[y] + ((T >> y & 1) and not (T >> x & 1)) for y in range(x) if y & ~x == 0] + [0])
        w = chain(T)
        assert (max(best) >= 2) == (w is not None), T
        if w:
            a, b, c, d = w
            assert [T >> v & 1 for v in w] == [1, 0, 1, 0] and a & ~b == b & ~c == c & ~d == 0
    assert chain(0) is None and chain((1 << 64) - 1) is None and chain(0xAAAAAAAAAAAAAAAA) is None  # monotone x0: none
    assert chain(0x5555555555555555) is None  # NOT x0: one fall
    print("twonot_gen demo ok")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--demo"]: demo()
    elif sys.argv[1:2] == ["--is-true"]: sys.exit(0 if chain(int(sys.argv[2])) else FALSE)
    elif len(sys.argv) == 3: main(*sys.argv[1:])
    else: die(OTHER, __doc__)
