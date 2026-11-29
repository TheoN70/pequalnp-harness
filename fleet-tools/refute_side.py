#!/usr/bin/env python3
"""refute_side.py: the Side-five/six "no AND/OR circuit of at most k gates, fan-in two, earlier wires, right on one row and
one column" units, `¬ (∃ C, Monotone2 C ∧ NestedCover.ReadsBack (2n) C ∧ C.size ≤ k ∧ Represents (fun i j => M.testBit (n*i+j)) C)`:
find a circuit with lsr (k gates), check it in Python (ReadsBack, the n*n one-a-side points), and write the Lean proof of the
unit's NEGATION (its refute twin) `¬ ¬ (∃ C, ...)` as `fun h => h ⟨C0, ...⟩`, the circuit term being circuit2lean's.

usage: refute_side.py <lease.json> <out.lean> [--twin-statement FILE] [--secs 30]
  lease: the "no" unit or its refute twin (statement `¬ ¬ ...` / `¬ (¬ ...)`); out: the twin's Lean file.
Exit 0 written (a circuit <= k exists: the "no" unit is false), 2 none found in --secs (no claim), 3 not this family.
Two methods agree before exit 0: lsr's circuit, then circuit2lean's own Python evaluation on the promise rows; Lean decides.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import circuit2lean as c2l, autosolve

NEG = re.compile(r"¬\s*\((.*)\)\s*", re.S)

def strip_neg(st):   # "¬ (X)" -> X, also through circuit2lean.unwrap's "( ... )"
    m = NEG.fullmatch(c2l.unwrap(st).strip())
    return m.group(1).strip() if m else None

def main():
    a = sys.argv[1:]; leasep, outp = a[0], a[1]
    gap = json.load(open(leasep))["gap"]; st = c2l.unwrap(gap["statement"]).strip()
    inner = strip_neg(st)                       # the "no" unit: ¬ (∃ ...)  ->  ∃ ...
    if inner is not None and strip_neg(inner) is not None:   # a twin lease: ¬ ¬ (∃ ...) / ¬ (¬ (∃ ...))
        inner = strip_neg(inner); twin = st
    elif inner is not None:
        twin = "¬ (%s)" % st                     # the twin of a "no" unit (the desk's refute statement, to confirm on a real lease)
    else:
        sys.exit(3)
    if "--twin-statement" in a: twin = open(a[a.index("--twin-statement") + 1]).read().strip()
    parts = c2l.rep_parts(inner)
    if not parts or not c2l.SIDE.fullmatch(inner): print("not the Side-table shape", file=sys.stderr); sys.exit(3)
    n, m, body, k = parts
    mask = int(c2l.REP_MASK.fullmatch(body).group(1))
    c = autosolve.lsr(n, m, mask, k, int(a[a.index("--secs") + 1]) if "--secs" in a else 30)
    if c is None: print("lsr: no circuit with %d gates" % k, file=sys.stderr); sys.exit(2)
    c2l.check_rows(c, c2l.one_a_side(n, m, mask))   # second method: our own evaluation on the n*m promise rows (exits on a mismatch)
    pos = dict(gap, statement=inner)
    text = c2l.lean_rep(pos, c, parts)             # ⟨C0, ok0, size, ReadsBack, Represents⟩ for the ∃ statement
    mod = gap["module"]
    head = "theorem %s : %s :=\n  ⟨" % (mod, inner)
    assert text.count(head) == 1, "circuit2lean's theorem line changed"
    text = text.replace(head, "theorem %s : %s :=\n  fun h => h ⟨" % (mod, twin))
    text = text[:text.rindex("⟩")] + "⟩" + text[text.rindex("⟩") + 1:]
    open(outp, "w", encoding="utf-8").write(text)
    print("%s: %d gates <= %d, %d bytes (refute twin of a false \"no\" unit)" % (outp, len(c["gates"]), k, len(text.encode())))

if __name__ == "__main__":
    main()
