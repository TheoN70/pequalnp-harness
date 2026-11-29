#!/usr/bin/env python3
"""skip_shape.py: does a lease belong to a family in SKIP_FAMILIES? By its title (the regex itself) or by its statement shape
(Orchestrator 2026-11-29: the Side-table wave hid a known family behind new titles), so a renamed title is still caught.
  python3 -I skip_shape.py <lease.json> <SKIP_FAMILIES regex>     exit 0 skip, 1 keep (grab.sh fam())
  python3 -I skip_shape.py --demo                                   one lease per family from master/leases/
A statement key applies only while its family's title phrase is in SKIP_FAMILIES: lifting the family lifts both.
"""
import json, os, re, sys

SHAPES = {   # title phrase in SKIP_FAMILIES -> regex on the statement (whitespace collapsed to one space)
    "Can one NOT gate shorten edge detection":   # the negation of "one NOT gate saves nothing" (one NOT allowed, i = j)
        r"^¬ \(∀ \(gates : List PEqualNP\.CircuitLowerBounds\.Gate\) \(o : ℕ\),.*GateOp\.not → \(gates\.get j\)\.op = PEqualNP\.CircuitLowerBounds\.GateOp\.not → i = j\)",
    "Rule out a shared AND/OR circuit":          # one circuit for a mask and (another output) its complement
        r"^¬ \(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit,.*PEqualNP\.Represents\.Represents \(fun [^)]*=> !\(.*\{ C with output := j \}",   # not the "Produce ..." side
    "Eight-input vertex cover and two marked parity":
        r"let cover := ∀ i j : Fin \d+, i < j → graph\.testBit \(j\.val\*\(j\.val-1\)/2\+i\.val\) = true →",
    "optimal fan-in-two AND/OR equality":        # the signed two-name tests determinant family
        r"let probe := fun \(f : Fn\) \(e : Fin k × Fin k\) =>",
}

def skipped(gap, skip):
    if not skip: return False
    if re.search(skip, str(gap.get("title", ""))): return True
    st = re.sub(r"\s+", " ", str(gap.get("statement", "")))
    return any(p in skip and re.search(r, st) for p, r in SHAPES.items())

if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["--demo"]:
        L = os.path.join(os.path.dirname(os.path.realpath(__file__)), "..", "master", "leases")
        ids = {"Can one NOT gate shorten edge detection": "L-meta-26049", "Rule out a shared AND/OR circuit": "L-clb-150",
               "Eight-input vertex cover and two marked parity": "L-meta-42690", "optimal fan-in-two AND/OR equality": "L-meta-32064"}
        ok = True
        for p, i in ids.items():
            try: g = json.load(open(os.path.join(L, i + ".json")))["gap"]
            except OSError: print("no lease", i); continue
            g2 = dict(g, title="renamed")
            ok &= skipped(g2, p) and not skipped(g2, "something else") and bool(re.search(SHAPES[p], re.sub(r"\s+", " ", g["statement"])))
            ok &= all(not re.search(r, re.sub(r"\s+", " ", g["statement"])) for q, r in SHAPES.items() if q != p)   # no cross-match
        print("skip_shape demo", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
    sys.exit(0 if skipped(json.load(open(a[0]))["gap"], a[1]) else 1)
