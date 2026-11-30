#!/usr/bin/env python3
"""table2_7_gen.py: Table 2 on seven inputs, "Increasing seven-input function with table T: each fan-in-two AND/OR/NOT
circuit for it has an AND/OR one no larger" (~1,100 prove units posted 2026-11-30 14:35):
  ∀ s, HasCircuitSize 7 f s → ∃ C, Monotone2 C ∧ C.size ≤ s ∧ C computes f.
Route: value7_gen's file for k = M, the AND/OR size (the live-set engine of #101717 proves every AND/OR/NOT circuit has
>= M gates; the M-gate AND/OR witness is the C), plus `witness_mono` and `solveT2` (the engine already has a `solve`) before `end sevenin` and the unit's own
theorem (`fun s h => <aux>.solveT2 s h`), the shape of dennisjtaylor's open PR #117504 (L-meta-114365). value7_gen is
imported, not changed (Harness2's file). Only data changes; a table whose signed size is below M fails at compile.

  sat-venv/bin/python -I fleet-tools/table2_7_gen.py <lease.json> <out.lean> [--witness JSON] [--witness-out JSON]
     prints "k=M module=PEqualNP.Outside.L_meta_N"; the witness comes from --witness, else value7_wit's cache
     master/leases/value7/<T>.json, else lst (value7_gen.witness, k <= VALUE7_KMAX 11 without a cached witness)
  ... --demo   builds a fake lease on 101717's table + witness and checks the tail (no compile)
Exit 3 not this family / not monotone, 2 no witness (or k above the cap).
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import value7_gen as V

TITLE = re.compile(r"^Increasing seven-input function with table (\d+): each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger$")
CACHE = os.path.join(HERE, "..", "master", "leases", "value7")

def log(*a): print(*a, file=sys.stderr, flush=True)

def tail(k, aux):
    return ("""theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

theorem solveT2 (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gates, o⟩, fits, size, computes⟩ := h
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hws : witness.size = %d := rfl
  have hf : ∀ y : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (computes y).trans (f_target y).symm
  have hge : %d ≤ gates.length := by
    by_contra hlt
    exact iroot gates.length (by omega) (bridge ⟨gates, o⟩ fits hf)
  exact ⟨witness, witness_mono, by omega, witness_eval⟩

""" % (k, k))

def build(gid, T, stmt, gates):
    aux = "L_meta_%s_aux" % gid.split("-")[-1]
    name = "PEqualNP.Outside.L_meta_%s" % gid.split("-")[-1]
    k = len(gates)
    src = V.lean(T, k, gates, aux)
    a = src.index("end sevenin\n")
    src = src[:a] + tail(k, aux) + src[a:]
    b = src.index("\ntheorem PEqualNP.Outside.%s :" % aux)
    src = src[:b] + "\ntheorem %s : %s :=\n  fun s h => PEqualNP.Outside.%s.solveT2 s h\n" % (name, stmt, aux)
    return k, name, src

def cached(T):
    p = os.path.join(CACHE, "%d.json" % T)
    try: return [tuple(g) for g in json.load(open(p))]
    except (OSError, ValueError): return None

def main(a):
    arg = lambda key: a[a.index(key) + 1] if key in a else None
    pos = [x for j, x in enumerate(a) if not x.startswith("--") and (j == 0 or a[j - 1] not in ("--witness", "--witness-out"))]
    if a == ["--demo"]:
        stmt = ("∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit %d (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → "
                "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = "
                "Nat.testBit %d (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)") % (V.TT, V.TT)
        k, name, src = build("L-meta-990007", V.TT, stmt, V.TWIT)
        ok = (k == 10 and src.count("theorem solveT2 (s") == 1 and src.rstrip().endswith("fun s h => PEqualNP.Outside.L_meta_990007_aux.solveT2 s h")
              and "namespace PEqualNP.Outside.L_meta_990007_aux" in src and "V_meta_104129" not in src and "theorem witness_mono" in src
              and src.index("theorem solveT2 (s") < src.index("end sevenin"))
        if os.environ.get("T27_DEMO_OUT"): open(os.environ["T27_DEMO_OUT"], "w", encoding="utf-8").write(src)
        print("table2_7_gen demo", "ok" if ok else "FAILED", "(%d bytes)" % len(src.encode())); sys.exit(0 if ok else 1)
    g = json.load(open(a[0]))["gap"]
    m = TITLE.match(g.get("title", ""))
    st = g.get("statement") or ""
    if not m or "HasCircuitSize 7" not in st or "Monotone2 C" not in st or str(m[1]) not in st:
        log("not a seven-input Table 2 lease"); sys.exit(3)
    if (g.get("imports") or ["PEqualNP.Defs"]) != ["PEqualNP.Defs"]: log("imports", g.get("imports")); sys.exit(3)
    T = int(m[1])
    if not V.monotone(T): log("table not monotone"); sys.exit(3)
    gates = [tuple(x) for x in json.load(open(arg("--witness")))] if arg("--witness") else cached(T)
    if gates is None:
        gates = V.witness(T, 16)
        if gates is None: log("lst: no AND/OR circuit within the cap"); sys.exit(2)
    elif len(gates) > 12:
        log("cached witness has %d gates > 12: not tried" % len(gates)); sys.exit(2)
    k, name, src = build(g["id"], T, st, gates)
    if len(src.encode()) > 512 * 1024: log("file over 512 KiB"); sys.exit(2)
    open(pos[1], "w", encoding="utf-8").write(src)
    if arg("--witness-out"): json.dump(gates, open(arg("--witness-out"), "w"))
    log("%s: %d bytes, k = %d" % (pos[1], len(src.encode()), k))
    print("k=%d module=%s" % (k, name))

if __name__ == "__main__":
    main(sys.argv[1:])
