#!/usr/bin/env python3
"""cole_gen.py: value units (n = 6 or 7 inputs, "... at most VALUE gates, and none smaller") on Cole's merged engine
(L_meta_70857, open-goat/pequalnp-proofs #75192; ~2,000 merged files use its `bound_from_search`; engine copied verbatim in
templates/value_cole_70857.lean, lines 3-487). The lower bound counts binary gates only (NOT free): it holds when the
free-NOT size of f is k too. Per unit: target, 128 (true point, false point) pairs as 6 / 7 input words of BitVec 256, a
k-gate witness; the kernel runs `search (k-1) rows = false` (port: cole_engine.py) and checks the witness and the sample.
  python3 -I cole_gen.py <lease.json> [--witness W.json] <out.lean>                  prints "k=K module=<module>"
  python3 -I cole_gen.py --table T [--n 6|7] --id L-meta-N [--witness-out W.json] <out.lean>   dry, no lease (statement rebuilt)
k: n = 6 the exact size by CEGAR (value6_gen.size); n = 7 the least G of an lst mode 1 circuit (COLE_LST_S 8 s x 4 seeds per
G, from COLE_G0 12), exact because the rejection at G-1 proves G. --witness-out keeps k, circuit and rows (value7_cache);
--witness rebuilds that file with no search (the rows are checked to reject again).
Pairs: Hamming-1 boundary pairs first (the hardest to separate), then seeded random fill; up to COLE_TRIES (40) samples,
each checked by the port before anything is written. Exit 0 written, 2 no sample rejects (free-NOT size < k, or unlucky,
or COLE_DEADLINE_S 240 s spent: 7 inputs at k >= 13, search 12+ in Python), 3 not this family.
"""
import json, os, random, re, sys, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import cole_engine
from value6_gen import size, TOKEN, log

TPL = os.path.join(HERE, "templates", "value_cole_70857.lean")
FN = "(fun x : Fin %d → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
STMT = "PEqualNP.MetaComplexity.HasCircuitSize %d %s @@VALUE@@ ∧\n  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize %d %s t → @@VALUE@@ ≤ t"

def parse(g):
    flat = re.sub(r"\s+", " ", g.get("template") or "")
    m = re.search(r"HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) @@VALUE@@ ∧", flat)
    if not m or flat.count(TOKEN) != 2 or "∀ t : ℕ" not in flat: return None
    n, T = int(m[1]), int(m[2])
    return (n, T) if n in (6, 7) and T < 2 ** (2 ** n) and flat.count("(%d : ℕ)" % T) == 2 else None

def samples(n, T, tries, seed=1):
    ones = [r for r in range(2 ** n) if T >> r & 1]; zeros = [r for r in range(2 ** n) if not T >> r & 1]
    edge = [(a, a ^ (1 << i)) for a in ones for i in range(n) if not T >> (a ^ (1 << i)) & 1]
    allp = [(a, b) for a in ones for b in zeros]
    for t in range(tries):
        rnd = random.Random(seed + t)
        base = list(edge); rnd.shuffle(base); base = base[:128 if t % 2 == 0 else 64]
        rest = [p for p in allp if p not in set(base)]; rnd.shuffle(rest)
        ps = (base + rest)[:128]
        while len(ps) < 128: ps.append(ps[len(ps) % max(1, len(ps))])   # few pairs: repeat (search ignores repeats)
        yield ps

def word256(w): return "(" + " ++ ".join("0x%016x#64" % (w >> (64 * j) & (2 ** 64 - 1)) for j in (3, 2, 1, 0)) + " : BitVec 256)"

def lean_file(ident, n, T, k, rows, circ, stmt):
    src = open(TPL, encoding="utf-8").read().split("\n")
    assert src[1] == "namespace PEqualNP.Outside.V_meta_70857__k8" and src[485].startswith("        exact ⟨t,ht,Or.inr"), "template moved"
    ns = "PEqualNP.Outside." + ident
    s = "\n".join([src[0], "namespace " + ns] + src[2:487]) + "\n\n"
    s += "def target (x : Fin %d → Bool) : Bool :=\n  Nat.testBit (%d) (∑ i : Fin %d, if x i then 2 ^ (i : ℕ) else 0)\n\n" % (n, T, n)
    s += "\n".join(src[490:521]).replace("inputs.length = 6", "inputs.length = %d" % n).replace("search 7 inputs", "search %d inputs" % (k - 1)) \
        .replace("Fin 6", "Fin %d" % n).replace("    7 < binaryCost gs", "    %d < binaryCost gs" % (k - 1)) \
        .replace("search_complete ht 7 inputs", "search_complete ht %d inputs" % (k - 1)) + "\n\n"
    gl = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in circ["gates"])
    s += "def rows : List W := [%s]\n" % ", ".join(map(word256, rows))
    s += "def witness : Circuit := ⟨[%s], %d⟩\n" % (gl, circ["output"])
    opt = "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
    s += opt + "theorem reject : search %d rows = false := by\n  decide +kernel\n\n" % (k - 1)
    s += opt + "theorem witness_ok : ∀ x : Fin %d → Bool, Circuit.eval witness (List.ofFn x) = target x := by\n  decide +kernel\n\n" % n
    s += opt + "theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by\n  decide +kernel\n\n"
    s += "theorem checked : %s := by\n" % stmt
    s += "\n".join(src[541:549]).replace("    omega", "    omega") + "\n"
    s += "end %s\ntheorem %s : (%s) := %s.checked\n" % (ns, ns, stmt, ns)
    return s

def lst_ub(n, T, vmax, secs=None, seeds=4):
    """least G with an lst mode 1 (AND/OR/NOT) circuit, going down from the first G found (Harness2 2026-11-30: CEGAR from
    s = 0 at 7 inputs ran > 10 min at k = 11); the Cole rejection at G-1 then proves G exact. (G, circ) or None."""
    import subprocess
    secs = secs or float(os.environ.get("COLE_LST_S", "8"))
    def one(G):
        ps = [subprocess.Popen([os.path.join(HERE, "lst"), "1", str(G), str(s + 1), str(secs), str(n), str(T >> 64), str(T & (2 ** 64 - 1))],
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True) for s in range(seeds)]
        outs = [p.communicate()[0] for p in ps]
        for o in outs:
            if o.startswith("FOUND"):
                gates = []
                for m in re.finditer(r"^w(\d+) = (AND|OR|NOT)\(w(\d+)(?:,w(\d+))?\)$", o, re.M):
                    gates.append((m[2].lower(), [int(m[3])] + ([int(m[4])] if m[4] else [])))
                return {"gates": gates, "output": n + len(gates) - 1}
        return None
    best, G = None, int(os.environ.get("COLE_G0", "12"))
    c = one(G)
    while c is None and G < vmax:   # go up until a circuit is found
        G += 1; c = one(G)
    if c is None: return None
    while c is not None:
        best = (G, c); G -= 1
        if G < 1: break
        c = one(G)
    return best

def deadline():   # COLE_DEADLINE_S (240; under value7_cache's rrun -t 6m and autosolve's COLE_S / VALUE7_S): exit 2, never a kill
    import signal
    def hit(*_): log("COLE_DEADLINE_S (%s s) spent: no claim" % os.environ.get("COLE_DEADLINE_S", "240")); os._exit(2)
    signal.signal(signal.SIGALRM, hit); signal.alarm(int(os.environ.get("COLE_DEADLINE_S", "240")))

def generate(g, n, T, t0, wit_in=None, wit_out=None):
    deadline()
    vmax = g.get("value_max") if type(g.get("value_max")) is int else 64
    if wit_in:   # the cache's witness (value7_cache.py): circuit + rows of a file that compiled
        w = json.load(open(wit_in)); k, circ, rows = w["k"], {"gates": [tuple(x) for x in w["gates"]], "output": w["output"]}, w["rows"]
        if cole_engine.search(k - 1, rows): log("cached rows do not reject at %d" % (k - 1)); sys.exit(2)
    else:
        rows = None
        r = size(n, T, vmax) if n == 6 else lst_ub(n, T, vmax)
        if r is None: log("no circuit within value_max", vmax); sys.exit(3 if n == 6 else 2)
        k, circ = r[0], r[1]
    log("k=%d, %.0f s" % (k, time.time() - t0))
    if k == 0: log("k = 0: not this engine"); sys.exit(3)
    if n == 6 and rows is None:   # free-NOT binary size by live mode 1: < k means no sample can reject (5 of the 18 nofit tables, 2026-11-30)
        import subprocess
        o = subprocess.run([os.path.join(HERE, "live"), "%016x" % T, "0x3f", "1", "0", "0", str(k - 1)], capture_output=True, text=True,
                           timeout=int(os.environ.get("COLE_LIVE_S", "120"))).stdout
        f = re.search(r"^N=(\d+) FOUND", o, re.M)
        if f: log("free-NOT size %s < k = %d: Cole's engine cannot prove it" % (f[1], k)); sys.exit(2)
    ident = "V_%s__k%d" % (g["id"][2:].replace("-", "_"), k)
    stmt = str(k).join(g["template"].split(TOKEN))
    from circuit2lean import evaluate
    for x in range(2 ** n): assert evaluate(circ, [bool(x >> i & 1) for i in range(n)]) == bool(T >> x & 1), "witness wrong at %d" % x
    # the kernel's cost = nodes of the un-memoised search (cole_engine.cost): 77-2,697 nodes compiled in 3.0-6.1 GB; 104129's
    # 214,077 nodes passed 12 GB (OOM). The cheapest of the first COLE_PICK (4) rejecting samples, refused above COLE_MAX_NODES (5000)
    mx = int(os.environ.get("COLE_MAX_NODES", "5000"))
    if rows is None:
        best, rej = None, 0
        for t, ps in enumerate(samples(n, T, int(os.environ.get("COLE_TRIES", "40")))):
            cand = cole_engine.columns(n, [p[0] for p in ps], [p[1] for p in ps])
            if len(set(cand)) < n: continue   # bound_from_search needs inputs.Nodup
            t1 = time.time(); hit = cole_engine.search(k - 1, cand)
            c = None if hit else cole_engine.cost(k - 1, cand, mx)
            log("sample %d: search %d = %s, kernel nodes %s (%.1f s)" % (t, k - 1, hit, c if hit or c else "> %d" % mx, time.time() - t1))
            if hit: continue
            rej += 1
            if c is not None and (best is None or c < best[0]): best = (c, cand)
            if rej >= int(os.environ.get("COLE_PICK", "4")) and best: break
            if rej >= 8: break
        if best is None:
            log("no sample rejects at %d binary gates within %d kernel nodes (%d reject, all dearer)" % (k - 1, mx, rej) if rej else
                "no sample rejects at %d binary gates (free-NOT size < k, or the samples)" % (k - 1)); sys.exit(2)
        rows = best[1]; log("kept a sample of %d kernel nodes" % best[0])
    else:
        c = cole_engine.cost(k - 1, rows, mx)
        if c is None: log("cached rows past %d kernel nodes" % mx); sys.exit(2)
    for j in range(256):   # sample_ok, as the kernel will check it
        p = sum((rows[i] >> j & 1) << i for i in range(n)); assert (T >> p & 1) == (j < 128)
    if wit_out: json.dump({"k": k, "gates": circ["gates"], "output": circ["output"], "rows": rows}, open(wit_out, "w"))
    return k, ident, lean_file(ident, n, T, k, rows, circ, stmt)

def main(a):
    t0 = time.time()
    opt = lambda f: a[a.index(f) + 1] if f in a else None
    wit_in, wit_out = opt("--witness"), opt("--witness-out")
    pos = [x for i, x in enumerate(a) if not x.startswith("--") and (i == 0 or a[i - 1] not in ("--witness", "--witness-out", "--id", "--n", "--table"))]
    if a and a[0] == "--table":
        T, gid, out = int(a[1], 0), opt("--id"), pos[-1]
        n = int(opt("--n") or 6)
        g = {"id": gid, "template": STMT % (n, FN % (n, T), n, FN % (n, T))}
    else:
        g = json.load(open(pos[0]))["gap"]; out = pos[1]
        p = parse(g)
        if p is None: log("not a 6/7-input value statement"); sys.exit(3)
        n, T = p
    k, ident, text = generate(g, n, T, t0, wit_in, wit_out)
    open(out, "w").write(text)
    log("%s: %d bytes, %.0f s" % (out, len(text.encode()), time.time() - t0))
    print("k=%d module=PEqualNP.Outside.%s" % (k, ident))

if __name__ == "__main__":
    main(sys.argv[1:])
