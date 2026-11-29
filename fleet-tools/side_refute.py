#!/usr/bin/env python3
"""side_refute.py: the Lean negation of a Side-table unit (wave of 2026-11-29), from the RepSizeAtMost one.
  python3 -I fleet-tools/side_refute.py <lease.json> -o <out.lean>     lease of the "an" unit (refuted) or of its "no" twin
  python3 -I fleet-tools/side_refute.py --demo                         writes 62458's (5x5, k = 8) and checks the wrapper
¬ ∃ C, Monotone2 C ∧ ReadsBack (2n) C ∧ C.size ≤ k ∧ Represents A C follows from ¬ RepSizeAtMost A k (drop ReadsBack):
rep_lower_gen.py writes the latter (5x5, k <= |R| + 1), renamed `<id>.rep`; a two-line wrapper proves the unit.
Exit 0 written, 1 no generator covers it (6x6, k > |R| + 1, other shape).
"""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import circuit2lean as c2l

def drop_zeros(n, T, keep=16):   # rep_lower_gen holds <= 16 zero-points; any subset is sound, Lean judges whether the search
    # still succeeds (Orchestrator 2026-11-29: 5 units had 17-18). Drop the least constraining: fewest one-points in row + column
    Z = [p for p in range(n * n) if not T >> p & 1]
    ones = lambda p: sum(T >> (n * (p // n) + v) & 1 for v in range(n)) + sum(T >> (n * u + p % n) & 1 for u in range(n))
    return sorted(sorted(Z, key=lambda p: (ones(p), -p))[:max(0, len(Z) - keep)])

def side_text(st, ident):
    pos = st.strip()
    if pos.startswith("¬"): pos = pos[1:].strip()
    sd = c2l.SIDE.fullmatch(c2l.unwrap(pos))
    if not sd or int(sd[4]) != int(sd[5]) or int(sd[7]) != int(sd[5]) or int(sd[2]) != 2 * int(sd[4]): return None
    n, T, k = int(sd[4]), int(sd[6]), int(sd[3])
    if n != 5: return None   # rep_lower_gen: 5x5 / 4x5 / 3x5 masks only; the side shape is square
    if sd[1] != "Monotone2": return None   # FanInTwo allows NOT gates: a monotone lower bound says nothing (61922: Lean refused)
    drop = drop_zeros(n, T)
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "rep_lower_gen.py"), "--raw", "5", "5", str(T), str(k), ident]
                       + (["--drop-zero", ",".join(map(str, drop))] if drop else []), capture_output=True, text=True)
    if r.returncode or not r.stdout: return None
    head, end = "theorem PEqualNP.Outside.%s :" % ident, "end PEqualNP.Outside.%s\n" % ident
    assert r.stdout.count(head) == 1 and r.stdout.count(end) == 1
    # `rep` inside the file's namespace (pnp.sh check refuses a declaration after its `end`: Master, 63948), then `end`, then the unit
    return r.stdout.replace(end, "").replace(head, "theorem rep :").rstrip("\n") + "\n\n" + end + (
        "\n-- the unit: drop the ReadsBack conjunct and use the RepSizeAtMost bound above\n"
        "theorem PEqualNP.Outside.%s : ¬ (%s) := by\n"
        "  rintro ⟨C, h1, -, h3, h4⟩\n"
        "  exact PEqualNP.Outside.%s.rep ⟨C, h1, h3, h4⟩\n" % (ident, c2l.unwrap(pos), ident))

def main(a):
    if a == ["--demo"]:
        st = ("∃ C : PEqualNP.CircuitLowerBounds.Circuit,\n  PEqualNP.MetaComplexity.Monotone2 C ∧\n  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧\n"
              "  C.size ≤ 8 ∧\n  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658019 (5 * i.val + j.val)) C")
        t = side_text(st, "L_meta_62458")
        ok = t is not None and "theorem rep :" in t and t.index("theorem rep :") < t.index("end PEqualNP.Outside.L_meta_62458") and t.rstrip().endswith("⟨C, h1, h3, h4⟩") \
            and side_text(st.replace("Fin 5", "Fin 6").replace("ReadsBack 10", "ReadsBack 12").replace("(5 *", "(6 *"), "X") is None
        print("side_refute demo", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
    g = json.load(open(a[0]))["gap"]; out = a[a.index("-o") + 1]
    t = side_text(g["statement"], g["module"].rsplit(".", 1)[1])
    if t is None: sys.exit(1)
    open(out, "w").write(t); print("%s: %d bytes" % (out, len(t.encode())), file=sys.stderr)

if __name__ == "__main__":
    main(sys.argv[1:])
