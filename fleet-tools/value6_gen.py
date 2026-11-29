#!/usr/bin/env python3
"""value6_gen.py: the `value` family "The six-input function with table T has an AND/OR/NOT circuit of fan-in two with at
most VALUE gates, and none smaller" (kind value, 2026-11-29): finds the exact size k and writes the V_ file for k.
  sat-venv/bin/python -I fleet-tools/value6_gen.py <lease.json> <out.lean>              prints "k=K module=<module>"
  sat-venv/bin/python -I fleet-tools/value6_gen.py --table T --id L-meta-N <out.lean>    dry, no lease (statement rebuilt)
  sat-venv/bin/python -I fleet-tools/value6_gen.py --demo                                 70576 (k = 6) and 75729 (k = 8)
Proof, in Hemmurs's shape (L-meta-75729, open-goat/pequalnp-proofs #77013; engine copied in templates/value_engine_75729.lean):
  upper  = a k-gate circuit, `decide` on the 64 rows;
  lower  = a gate-elimination chain f0 = f, f(j+1) = fj with input i set to b (`essential_drop`: i essential in fj,
           f(j+1) not constant, size f(j+1) = size fj - 1 checked by circsat on all rows), then at the last level
           `size_of_unsat2 n (k-1)` (PEqualNP.Library.LRAT.LinkN2) on a few rows, its CaDiCaL LRAT packed for
           `checkW_sound` (lrat/lrat2lean.py). No drop possible = flixen5's direct shape (L-meta-70576, #73824).
Search: exact sizes by CEGAR (circsat = LinkN.enc2, the CNF Lean builds: checked clause for clause on 70576's rows); the
chain goes as deep as it can (smaller n, smaller certificate), backtracking when the certificate passes 512 KiB.
Exit 0 written, 2 nothing (no chain fits 512 KiB), 3 not this family (shape, imports without LinkN2, k > value_max).
"""
import json, os, re, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "lrat"))
sys.set_int_max_str_digits(0)
import circsat
from circuit2lean import evaluate
import lrat2lean

CLONE = os.path.join(HERE, "..", "..", "pequalnp-proofs")
ENGINE = os.path.join(HERE, "templates", "value_engine_75729.lean")
TOKEN = "@@VALUE@@"
FN = "(fun x : Fin 6 → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
TEMPLATE = "PEqualNP.MetaComplexity.HasCircuitSize 6 %s @@VALUE@@ ∧\n  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 %s t → @@VALUE@@ ≤ t"
LIMIT = 512 * 1024

def log(*a): print(*a, file=sys.stderr, flush=True)

def parse(g):
    flat = re.sub(r"\s+", " ", g.get("template") or "")
    m = re.search(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", flat)
    if not m or flat.count(TOKEN) != 2 or flat.count("HasCircuitSize 6 ") != 2 or "∀ t : ℕ" not in flat or "Fin 6 → Bool" not in flat:
        return None
    T = int(m[1])
    return T if T < 2 ** 64 and flat.count("(%d : ℕ)" % T) == 2 else None

def bad_row(c, n, T):
    for r in range(2 ** n):
        if evaluate(c, [bool(r >> i & 1) for i in range(n)]) != bool(T >> r & 1): return r

def size(n, T, smax, s0=0):
    """exact size by CEGAR: (k, circuit, rows refuting k-1) or None when > smax"""
    rows = sorted({min(r for r in range(2 ** n) if T >> r & 1), min(r for r in range(2 ** n) if not T >> r & 1)})
    for s in range(s0, smax + 1):
        while True:
            c = circsat.solve(n, s, T, rows)
            if c is None: break
            r = bad_row(c, n, T)
            if r is None: return s, c, rows
            rows = sorted(rows + [r])
    return None

def at_least(n, T, s):   # size >= s ? (UNSAT of enc2 n (s-1) on all rows)
    return s <= 0 or circsat.solve(n, s - 1, T, list(range(2 ** n))) is None

def thin(n, T, s, rows):
    for r in list(rows):
        rest = [x for x in rows if x != r]
        if rest and circsat.solve(n, s, T, rest) is None: rows = rest
    return rows

def restrict(n, T, i, b):   # g(x) = f(insertBit i b x): table of g on n-1 inputs
    g = 0
    for r in range(2 ** (n - 1)):
        rf = (r & ((1 << i) - 1)) | (b << i) | ((r >> i) << (i + 1))
        g |= (T >> rf & 1) << r
    return g

def drops(n, T, k):
    """(i, b, g, x0, x1, y0, y1) with size g = k - 1 exactly (i essential in f, g not constant)"""
    out = []
    for i in range(n):
        ess = [r for r in range(2 ** n) if not r >> i & 1 and (T >> r & 1) != (T >> (r | 1 << i) & 1)]
        if not ess: continue
        for b in (0, 1):
            g = restrict(n, T, i, b)
            ones = [r for r in range(2 ** (n - 1)) if g >> r & 1]; zeros = [r for r in range(2 ** (n - 1)) if not g >> r & 1]
            if not ones or not zeros: continue
            if at_least(n - 1, g, k - 1): out.append((i, b, g, ess[0], ess[0] | 1 << i, zeros[0], ones[0]))
    return out

def cadical():
    lean = subprocess.run(["elan", "which", "lean"], cwd=os.path.join(CLONE, "lean"), capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(os.path.dirname(lean), "cadical")

def certificate(n, T, s, rows):
    """the smaller of CaDiCaL's default and --unsat proofs (77088's 4-input leaf: 2.0 MB vs 1.39 MB; k = 8 files sit near 512 KiB)"""
    best = None
    with tempfile.TemporaryDirectory() as tmp:
        cnf, lr = os.path.join(tmp, "f.cnf"), os.path.join(tmp, "f.lrat")
        circsat.write_cnf(circsat.encode(n, s, T, rows), cnf)
        for opts in ([], ["--unsat"]):
            rc = subprocess.run([cadical(), "-q", "--lrat", "--binary=false"] + opts + [cnf, lr], stdout=subprocess.DEVNULL).returncode   # its "s UNSATISFIABLE" off our stdout
            if rc != 20: raise SystemExit("cadical rc=%d on n=%d s=%d (expected UNSAT)" % (rc, n, s))
            fk, toks = lrat2lean.convert(lrat2lean.read_cnf(cnf), lr)
            W = max(max(fk), max(toks)).bit_length()
            t = "def c_W : Nat := %d\n" % W + lrat2lean.lean_list("c_Kw", lrat2lean.pack(fk, W)) + lrat2lean.lean_list("c_Pw", lrat2lean.pack(toks, W))
            if best is None or len(t) < len(best): best = t
    return best

def leaf(n, T, k):
    """(rows, cert text) proving size >= k at this level, or (None, "") for k = 0"""
    if k == 0: return None, ""
    rows = sorted({min(x for x in range(2 ** n) if T >> x & 1), min(x for x in range(2 ** n) if not T >> x & 1)})
    while True:   # CEGAR at s = k-1 only: every SAT circuit is wrong somewhere
        c = circsat.solve(n, k - 1, T, rows)
        if c is None: break
        rows = sorted(rows + [bad_row(c, n, T)])
    rows = thin(n, T, k - 1, rows)
    return rows, certificate(n, T, k - 1, rows)

def chains(n, T, k, budget):
    """yield chains [(n, T, k, drop)] deepest first; drop = (i, b, g, x0, x1, y0, y1) or None at the leaf"""
    for d in drops(n, T, k) if n > 1 and k > 0 else []:
        for rest in chains(n - 1, d[2], k - 1, budget):
            yield [(n, T, k, d)] + rest
    yield [(n, T, k, None)]

def lean_file(ident, chain, rows, cert, circ, stmt, imports):
    ns = "PEqualNP.Outside." + ident
    s = "".join("import %s\n" % m for m in imports)
    s += "\nnamespace %s\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN\n\n" % ns
    for j, (n, T, k, _) in enumerate(chain): s += "def fn%d (x : Fin %d → Bool) : Bool := (%d : ℕ).testBit (tableIndex x)\n" % (j, n, T)
    s += "\n" + "".join(l for l in open(ENGINE) if not l.startswith("-- ")) + "\n"
    m = len(chain) - 1; n, T, k, _ = chain[m]
    if k == 0:
        s += "theorem lower_%d : ∀ t : ℕ, HasCircuitSize %d fn%d t → 0 ≤ t :=\n  fun t _ => Nat.zero_le t\n\n" % (m, n, m)
    else:
        s += "def rows : List ℕ := [%s]\n\ndef F : List (List ℕ) := enc2 %d %d (rowFun %d fn%d) rows\n\n" % (",".join(map(str, rows)), n, k - 1, n, m)
        s += cert + "\nset_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat : ¬ FormulaSat F :=\n"
        s += "  checkW_sound F (unpack c_W c_Kw) c_W c_Pw (by decide +kernel)\n\n"
        s += "theorem lower_%d : ∀ t : ℕ, HasCircuitSize %d fn%d t → %d ≤ t :=\n  size_of_unsat2 %d %d fn%d rows (by decide) unsat\n\n" % (m, n, m, k, n, k - 1, m)
    for j in range(m - 1, -1, -1):
        n, T, k, (i, b, g, x0, x1, y0, y1) = chain[j]
        s += ("theorem lower_%d : ∀ t : ℕ, HasCircuitSize %d fn%d t → %d ≤ t :=\n  essential_drop ⟨%d, by decide⟩ %s fn%d fn%d\n    (by decide)\n"
              "    (rowVec %d %d) (rowVec %d %d) (by decide) (by decide)\n    (rowVec %d %d) (rowVec %d %d) (by decide)\n    %d lower_%d\n\n"
              % (j, n, j, k, i, "true" if b else "false", j, j + 1, n, x0, n, x1, n - 1, y0, n - 1, y1, k - 1, j + 1))
    gl = ", ".join("Gate.mk GateOp.%s [%s]" % (op, ", ".join(map(str, a))) for op, a in circ["gates"])
    s += "def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [%s] %d\n\n" % (gl, circ["output"])
    s += "theorem upper : HasCircuitSize 6 fn0 %d :=\n  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩\n\nend %s\n\n" % (chain[0][2], ns)
    s += "theorem %s :\n  %s :=\n  ⟨%s.upper, %s.lower_0⟩\n" % (ns, stmt, ns, ns)
    return s

def generate(g, T, t0=None):
    t0 = t0 or time.time()
    vmax = g.get("value_max") if type(g.get("value_max")) is int else 64
    r = size(6, T, vmax)
    if r is None: log("no circuit within value_max", vmax); sys.exit(3)
    k, circ, _ = r
    log("k=%d, %.0f s" % (k, time.time() - t0))
    ident = "V_%s__k%d" % (g["id"][2:].replace("-", "_"), k)
    stmt = str(k).join(g["template"].split(TOKEN))
    tried, budget = set(), float(os.environ.get("VALUE_BUDGET_S", "400"))
    for chain in chains(6, T, k, None):
        n, Tm, km, _ = chain[-1]
        if (n, Tm) in tried: continue   # the same leaf reached by another order of drops
        tried.add((n, Tm))
        if time.time() - t0 > budget: log("VALUE_BUDGET_S (%d s) spent" % budget); break
        rows, cert = leaf(n, Tm, km)
        text = lean_file(ident, chain, rows, cert, circ, stmt, g.get("imports") or [])
        log("chain %s: leaf n=%d k=%d rows=%s, %d bytes, %.0f s" % ([(c[3][0], c[3][1]) for c in chain[:-1]], n, km,
            len(rows or []), len(text.encode()), time.time() - t0))
        if len(text.encode()) <= LIMIT: return k, ident, text
    log("no chain fits 512 KiB"); sys.exit(2)

def main(a):
    if a == ["--demo"]:
        ok = True
        for i, T, kk in (("L-meta-70576", 16909515401401501832, 6), ("L-meta-75729", 12885295103, 8)):
            g = {"id": i, "template": TEMPLATE % (FN % T, FN % T), "imports": ["PEqualNP.Defs", "PEqualNP.Library.LRAT.LinkN2"]}
            k, ident, text = generate(g, T)
            ok &= k == kk and ("essential_drop ⟨" in text) == (i == "L-meta-75729" or "lower_1" in text)
        print("value6_gen demo", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
    if a and a[0] == "--table":
        T, gid, out = int(a[1], 0), a[a.index("--id") + 1], a[-1]
        g = {"id": gid, "template": TEMPLATE % (FN % T, FN % T), "imports": ["PEqualNP.Defs", "PEqualNP.Library.LRAT.LinkN2"]}
    else:
        g = json.load(open(a[0]))["gap"]; out = a[1]
        T = parse(g)
        if T is None: log("not a six-input value statement"); sys.exit(3)
    if "PEqualNP.Library.LRAT.LinkN2" not in (g.get("imports") or []): log("imports lack LinkN2:", g.get("imports")); sys.exit(3)
    t0 = time.time()
    k, ident, text = generate(g, T, t0)
    open(out, "w").write(text)
    log("%s: %d bytes, %.0f s" % (out, len(text.encode()), time.time() - t0))
    print("k=%d module=PEqualNP.Outside.%s" % (k, ident))

if __name__ == "__main__":
    main(sys.argv[1:])
