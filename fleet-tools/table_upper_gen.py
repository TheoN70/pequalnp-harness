#!/usr/bin/env python3
# table_upper_gen.py <lease.json> <out.lean> | --demo : "Six-input truth table T has an AND/OR/NOT circuit with at most k gates"
# (kind prove, ~30 pts, posted 2026-12-02 23:26; Orchestrator's runbook): `HasCircuitSize n (fun x => (T : ℕ).testBit (tableIndex x)) k`.
# The desk's lease carries the witness in `sketch` ("AND(0,2), OR(4,5), ... Read output 17."); a circuit lst finds is the fallback.
# The proof is the merged shape (L_meta_131030 and siblings): ReplayCol.hasCircuitSize_of_colReplay ⟨gates, output⟩ (by decide +kernel),
# the kernel doing a few big-number ops per gate. The circuit is re-checked here by the same column replay (NATIVE-OK) before anything is written.
# Exit 0 written, 2 no circuit / sketch wrong, 3 not this family. Exit codes as gen_common.
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from gen_common import load_lease, match, precheck, write, die, HERE, OK, NOTHING, OTHER
STMT = r"HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => \((\d+) : ℕ\)\.testBit \((?:PEqualNP\.MetaComplexity\.)?tableIndex x\)\) (\d+)$"
OPS = {"AND": ".and", "OR": ".or", "NOT": ".not"}

def parse_sketch(s):
    gates = [(m[1], [int(v) for v in m[2].replace(" ", "").split(",")]) for m in re.finditer(r"\b(AND|OR|NOT)\(([\d, ]+)\)", s)]
    o = re.search(r"output (\d+)", s)
    return gates, (int(o[1]) if o else None)

def replay(n, T, gates, out):   # ReplayCol's colReplay in Python: one 2^n-bit column per wire
    R = 1 << n; ones = (1 << R) - 1
    w = [sum(1 << r for r in range(R) if r >> i & 1) for i in range(n)]
    for op, a in gates:
        if any(v >= len(w) for v in a) or (op == "NOT") != (len(a) == 1) or len(a) > 2: return False
        w.append(w[a[0]] ^ ones if op == "NOT" else w[a[0]] & w[a[1]] if op == "AND" else w[a[0]] | w[a[1]])
    return out < len(w) and w[out] == T

def lst_circuit(n, T, k, secs=20, seeds=4):
    for G in range(k, 0, -1)[:1]:   # k gates are enough: any circuit of <= k works, no need for the least
        ps = [subprocess.Popen([os.path.join(HERE, "lst"), "1", str(G), str(s + 1), str(secs), str(n), str(T >> 64), str(T & (2 ** 64 - 1))],
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True) for s in range(seeds)]
        for o in [p.communicate()[0] for p in ps]:
            if o.startswith("FOUND"):
                g = [(m[2], [int(m[3])] + ([int(m[4])] if m[4] else [])) for m in re.finditer(r"^w(\d+) = (AND|OR|NOT)\(w(\d+)(?:,w(\d+))?\)$", o, re.M)]
                if g and replay(n, T, g, n + len(g) - 1): return g, n + len(g) - 1
    return None

def render(g, n, gates, out):
    gs = ", ".join("⟨%s, [%s]⟩" % (OPS[op], ", ".join(map(str, a))) for op, a in gates)
    return "import Mathlib\n%s\n\ntheorem %s : (%s) := by\n  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay\n    ⟨[%s], %d⟩\n    (by decide +kernel)\n" % (
        "\n".join("import " + i for i in g.imports), "PEqualNP.Outside." + g.sid, g.statement, gs, out)

def main(lease, outp):
    g = load_lease(lease); m = match(g.statement, STMT); n, T, k = int(m[1]), int(m[2]), int(m[3])
    precheck(n <= 7 and "PEqualNP.Library.Helpers.ReplayCol" in g.imports, OTHER, "not the ReplayCol shape")
    gates, out = parse_sketch(str(g.raw.get("sketch") or ""))
    if out is None: out = n + len(gates) - 1
    if not (gates and len(gates) <= k and replay(n, T, gates, out)):
        print("sketch missing or wrong: lst", file=sys.stderr)
        r = lst_circuit(n, T, k); precheck(r, NOTHING, "no circuit of <= %d gates found" % k); gates, out = r
    print("NATIVE-OK %d gates (k=%d) output %d" % (len(gates), k, out))
    print("wrote %s (%d bytes)" % (outp, write(outp, render(g, n, gates, out)))); return OK

def demo():
    from gen_common import Gap   # merged L_meta_131030 (#?), byte for byte
    sk = "AND(0,2), OR(4,5), OR(1,3), AND(7,8), AND(3,6), NOT(8), AND(0,11), OR(9,12), AND(1,10), NOT(10), AND(13,15), OR(14,16). Read output 17."
    gates, out = parse_sketch(sk); assert len(gates) == 12 and out == 17 and gates[5] == ("NOT", [8])
    assert replay(6, 16136080731967225890, gates, out) and not replay(6, 16136080731967225891, gates, out)   # 131118's own sketch computes its table
    g30 = [("OR", [1, 4]), ("OR", [0, 5]), ("AND", [2, 6]), ("OR", [1, 3]), ("OR", [1, 8]), ("NOT", [8]), ("NOT", [7]), ("AND", [10, 12]), ("AND", [5, 11]), ("OR", [13, 14]), ("AND", [9, 15])]
    G = Gap("L-meta-131030", "", "PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084310932475364420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11",
            "PEqualNP.Outside.L_meta_131030", ["PEqualNP.Defs", "PEqualNP.Library.Helpers.ReplayCol"], "L_meta_131030", "", {})
    assert replay(6, 1084310932475364420, g30, 16)   # the merged circuit computes the merged table
    s = render(G, 6, g30, 16)
    assert "⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩" in s and s.endswith("⟩], 16⟩\n    (by decide +kernel)\n"), s
    print("table_upper_gen demo ok")

if __name__ == "__main__":
    if sys.argv[1:] == ["--demo"]: demo()
    elif len(sys.argv) == 3: sys.exit(main(sys.argv[1], sys.argv[2]))
    else: die(2, __doc__)
