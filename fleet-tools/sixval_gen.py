#!/usr/bin/env python3
"""sixval_gen.py: the value family "Six-by-six table T on one active row and one active column needs exactly VALUE AND/OR gates
of fan-in at most two, each reading earlier wires. No NOT." (kind value, ~110 pts, 312 offerable on 2026-12-01) at large k,
on odinfree's engine of open-goat/pequalnp-proofs#134376 (V_meta_124090__k14, Apache-2.0), copied verbatim in
templates/value6x6_odinfree_134376.lean (owner's order: copy the leaders' methods, citing them).

His proof is a DP over sub-rectangles of the 6x6 grid: base rows {1,3,5} x columns {1,3,4,5}, plus any of the extra rows
{0,2,4} and columns {0,2} (32 nodes p_0..p_31, bit b of the index = extra element b, p_31 = the whole grid). Node p_i is
`Imp mask L`: on that sub-rectangle every AND/OR circuit has >= L gates. L is the exact AND/OR size of the subgrid
(liverep; it matched his bounds on every node of 3 of his files); a node whose child (one extra element fewer, lowest
bit first) has the same L inherits it (`imp_inherit`), else `imp_of_chk` from all its non-trivial children's bounds,
cut over his 8 `splitKeys` when L >= 10 (one key below). Only nodes reachable from p_31 are written. The upper bound is
liverep's k-gate circuit for the whole grid; its size is k. Data otherwise: T only.

usage: python3 -I sixval_gen.py <lease.json> <out.lean>   (prints "k=K module=...")   |   --demo
Exit 0 written, 2 no exact k (liverep time-out on the whole grid) or base trivial, 3 not this family.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value6x6_odinfree_134376.lean")
TID, TT, TK = "V_meta_124090__k14", 179383364, 14
TITLE = re.compile(r"^Six-by-six table (\d+) on one active row and one active column needs exactly VALUE AND/OR gates of fan-in at most two")
BASE_R, BASE_C, EXTRA = [1, 3, 5], [1, 3, 4, 5], [("r", 0), ("r", 2), ("r", 4), ("c", 0), ("c", 2)]

def grid(i):
    rows = sorted(BASE_R + [x for b, (t, x) in enumerate(EXTRA) if i >> b & 1 and t == "r"])
    cols = sorted(BASE_C + [x for b, (t, x) in enumerate(EXTRA) if i >> b & 1 and t == "c"])
    return rows, cols

def mask(i): rows, cols = grid(i); return sum(1 << (6 * r + c) for r in rows for c in cols)

def _node(args):
    import autosolve
    T, i, secs, hi = args
    rows, cols = grid(i); m = mask(i)
    if T & m in (0, m): return i, 0, None   # constant on the subgrid: not a node
    sub = sum(((T >> (6 * r + c)) & 1) << (len(cols) * a + b) for a, r in enumerate(rows) for b, c in enumerate(cols))
    c = autosolve.liverep(len(rows), len(cols), sub, hi, secs)
    return i, (len(c["gates"]) if c else None), (c if i == 31 else None)

def sizes(T, secs, hi=16):
    """exact AND/OR size of every node's subgrid (liverep, SIXVAL_PAR nodes at once), None on a time-out; the whole grid's
    circuit under "wit". liverep has no 6x6 answer at k = 14 in 300 s (179383364): then lsr finds the circuit, from one
    gate above the best child bound up (an upper bound only: the top check proves the lower one in Lean)."""
    import multiprocessing as mp, autosolve
    with mp.Pool(int(os.environ.get("SIXVAL_PAR", "8"))) as pool:
        res = pool.map(_node, [(T, i, secs, hi) for i in range(32)], chunksize=1)
    L = {i: l for i, l, _ in res}; L["wit"] = next(c for i, _, c in res if i == 31)
    if L[31] is None:
        lo = max([L[31 & ~(1 << b)] or 0 for b in range(5)] or [0]) + 1
        for k in range(lo, hi + 1):
            c = autosolve.lsr(6, 6, T, k, int(os.environ.get("SIXVAL_LSR_S", "60")))
            if c: L[31], L["wit"] = len(c["gates"]), c; print("liverep time-out on the whole grid: lsr circuit of %d gates" % k, file=sys.stderr); break
    return L

def top_child(L):
    """his rule: p_31 checks from one child only, the whole grid minus the extra element whose subgrid bound is largest
    (k - 1 in his files: column 0 in #134376, row 4 in #134440, column 2 in #134436); below it, the lattice of the 4 others"""
    c = [31 & ~(1 << b) for b in range(5) if L.get(31 & ~(1 << b))]
    return max(c, key=lambda j: (L[j], -j)) if c else None

def tree(L):
    """nodes reachable from 31: {i: ("inherit", child) | ("chk", [children])}"""
    out = {}; top = top_child(L); e = 31 ^ top if top is not None else 0
    def need(i):
        if i in out: return
        if i == 31 and top is not None:
            if L[top] == L[31]: out[i] = ("inherit", top)
            else: out[i] = ("chk", [top])
            need(top); return
        kids = [i & ~(1 << b) for b in range(5) if i >> b & 1 and not (1 << b) & e and L.get(i & ~(1 << b))]
        same = [j for j in kids if L[j] == L[i]]
        if same: out[i] = ("inherit", same[0]); need(same[0]); return
        out[i] = ("chk", kids)
        for j in kids: need(j)
    need(31)
    return out

def emit(L, tr):
    so, so1 = "set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in\n", "set_option maxRecDepth 32000 in\n"
    done, txt = set(), []
    def go(i):
        if i in done: return
        kind, arg = tr[i]
        for j in ([arg] if kind == "inherit" else arg): go(j)
        done.add(i); m = "0x%x" % mask(i)
        if kind == "inherit":
            txt.append("theorem p_%d : Imp %s %d := imp_inherit (by decide) (by decide) (by decide) p_%d\n\n" % (i, m, L[i], arg)); return
        q = "[%s]" % ", ".join("(0x%x, %d)" % (mask(j), L[j]) for j in arg)
        txt.append("def q_%d : List (Nat × Nat) := %s\n\n" % (i, q))
        split = L[i] >= int(os.environ.get("SIXVAL_SPLIT_L", "10"))
        keys = (TOPSPLIT if i == 31 and TOPSPLIT else SPLIT) if split else ["FF"]
        for s, h in enumerate(keys):
            txt.append(so + "theorem p_%d_s%d : chk q_%d %s %d %s FF 1 = false := by decide +kernel\n\n" % (i, s, i, m, L[i] - 1, h))
        qproof = "(by intro e h; cases h)" if not arg else \
            "(by intro e h; simp only [q_%d, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with %s; %s)" % (
                i, " | ".join(["rfl"] * len(arg)), "; ".join("exact p_%d" % j for j in arg))
        if split:
            mproof = "(by intro p h; simp only [%s, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with %s; %s)" % (
                "topKeys" if keys is TOPSPLIT else "splitKeys", " | ".join(["rfl"] * len(keys)), "; ".join("exact p_%d_s%d" % (i, s) for s in range(len(keys))))
        else:
            mproof = "(by intro p h; simp only [oneKey, List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact p_%d_s0)" % i
        txt.append(so1 + "theorem p_%d : Imp %s %d :=\n  imp_of_chk (Q := q_%d) (M := %s) (by decide) (by decide) (by decide)\n    %s %s\n    %s\n\n" % (
            i, m, L[i], i, ("topKeys" if keys is TOPSPLIT else "splitKeys") if split else "oneKey", qproof,
            ("topComplete" if keys is TOPSPLIT else "splitComplete") if split else "oneComplete", mproof))
    go(31)
    return "".join(txt)

SPLIT = []; TOPSPLIT = []

def build(gid, T, L, wit, template):
    global SPLIT, TOPSPLIT
    k = L[31]; ident = "V_%s__k%d" % (gid.replace("L-", "").replace("-", "_"), k)
    s = open(TPL, encoding="utf-8").read()
    SPLIT = [h for h, _, _ in re.findall(r"\((0x[0-9a-f]+), (FF), (1)\)", re.search(r"^def splitKeys : .*$", s, re.M).group(0))]
    P = int(os.environ.get("SIXVAL_SHARDS", "8"))
    if P != len(SPLIT):   # a finer cover of the same first-gate keys (allKeys: his 8 masks are a round-robin split of them)
        keys = sorted(b for h in SPLIT for b in range(int(h, 16).bit_length()) if int(h, 16) >> b & 1)
        SPLIT = ["0x%x" % sum(1 << b for b in keys[i::P]) for i in range(P)]
        s = re.sub(r"^def splitKeys : .*$", lambda _: "def splitKeys : List (Nat × Nat × Nat) := [%s]" % ", ".join("(%s, FF, 1)" % h for h in SPLIT), s, flags=re.M)
    Pt = int(os.environ.get("SIXVAL_TOP_SHARDS", "0"))   # the top node alone cut finer (k = 15: its check dominates memory)
    TOPSPLIT = []
    if Pt:
        keys = sorted(b for h in SPLIT for b in range(int(h, 16).bit_length()) if int(h, 16) >> b & 1)
        TOPSPLIT = ["0x%x" % sum(1 << b for b in keys[i::Pt]) for i in range(Pt)]
        s = s.replace("theorem splitComplete : mFull splitKeys = true := by decide +kernel\n",
                      "theorem splitComplete : mFull splitKeys = true := by decide +kernel\n\ndef topKeys : List (Nat × Nat × Nat) := [%s]\n\n"
                      "theorem topComplete : mFull topKeys = true := by decide +kernel\n" % ", ".join("(%s, FF, 1)" % h for h in TOPSPLIT), 1)
    a = s.index("def q_0 : List (Nat × Nat) := []"); b = s.index("def witnessCircuit")
    s = s[:a] + emit(L, tree(L)) + s[b:]
    g = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, x))) for op, x in wit)
    s = re.sub(r"^def witnessCircuit : PEqualNP\.CircuitLowerBounds\.Circuit := .*$",
               lambda _: "def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩" % (g, 12 + len(wit) - 1), s, flags=re.M)
    s = s.replace("  rcases hg with " + " | ".join(["rfl"] * TK) + " <;> simp", "  rcases hg with " + " | ".join(["rfl"] * len(wit)) + " <;> simp")
    s = s.replace("    C.size ≤ %d ∧\n" % TK, "    C.size ≤ %d ∧\n" % k).replace("    %d ≤ C.size := by\n" % TK, "    %d ≤ C.size := by\n" % k)
    s = s.replace("  have hle : C.size ≤ %d := " % (TK - 1), "  have hle : C.size ≤ %d := " % (k - 1))
    s = s.replace("  exact no_rep %d p_31 " % (TK - 1), "  exact no_rep %d p_31 " % (k - 1))
    h = "theorem PEqualNP.Outside.%s : " % TID; a = s.index(h) + len(h); b = s.index(" := by\n", a)
    s = s[:a] + "(" + template.replace("@@VALUE@@", str(k)) + ")" + s[b:]
    s = re.sub(r"\b%d\b" % TT, str(T), s.replace(TID, ident))
    return ident, s

def main(a):
    g = json.load(open(a[0]))["gap"]; m = TITLE.match(g.get("title") or ""); tpl = g.get("template") or ""
    if not m or g.get("kind") != "value" or "Monotone2 C" not in tpl or "(i : Fin 6) (j : Fin 6)" not in tpl:
        print("not this value family", file=sys.stderr); sys.exit(3)
    T = int(m[1])
    if T & mask(0) in (0, mask(0)): print("base subgrid constant: his tree does not start", file=sys.stderr); sys.exit(2)
    L = sizes(T, float(os.environ.get("SIXVAL_LIVE_S", "300")))
    if not L.get(31) or not L.get("wit"): print("no exact AND/OR size for the whole grid (liverep time-out)", file=sys.stderr); sys.exit(2)
    tout = [i for i in range(31) if L[i] is None]
    if tout and os.environ.get("SIXVAL_ALLOW_TIMEOUTS") != "1":
        # L-meta-124472 (2026-12-01): 4 inner subgrids timed out, their bounds fell back to the children's, the tree had 10 nodes
        # and the file was killed at 8G locally and at 40G on the box. Every file that compiled had exact inner bounds.
        print("liverep time-out on inner subgrid(s) %s: the tree would be too weak (no claim)" % tout, file=sys.stderr); sys.exit(2)
    for i in range(32):   # a node liverep could not settle: the largest child bound is still a lower bound (inherit)
        if L[i] is None: L[i] = max([L[i & ~(1 << b)] or 0 for b in range(5) if i >> b & 1] or [0]) or 0
    wit = [(op, list(x)) for op, x in L["wit"]["gates"]]
    ident, s = build(g["id"], T, L, wit, tpl)
    if len(s.encode()) > 512 * 1024: print("over 512 KiB", file=sys.stderr); sys.exit(2)
    open(a[1], "w", encoding="utf-8").write(s)
    print("k=%d module=PEqualNP.Outside.%s nodes=%d" % (L[31], ident, len(tree(L))))

def demo():
    ref = open(TPL, encoding="utf-8").read()
    Ls = {int(i): int(l) for i, l in re.findall(r"^theorem p_(\d+) : Imp 0x[0-9a-f]+ (\d+)", ref, re.M)}
    for i, l in Ls.items(): assert mask(i) == int(re.search(r"^theorem p_%d : Imp (0x[0-9a-f]+)" % i, ref, re.M).group(1), 16), i
    L = {i: Ls.get(i, 0) for i in range(32)}
    # the nodes he did not compute stay 0 (not a node): his lattice and choices must come out of the rules
    tr = tree(L); assert set(tr) == set(Ls), (sorted(tr), sorted(Ls))
    h = "theorem PEqualNP.Outside.%s : (" % TID; a = ref.index(h) + len(h)
    tpl = ref[a:ref.index(" := by\n", a) - 1].replace("C.size ≤ 14 ∧", "C.size ≤ @@VALUE@@ ∧").replace("  14 ≤ C.size", "  @@VALUE@@ ≤ C.size")
    wit = [(op, [int(x) for x in y.split(", ")]) for op, y in re.findall(r"⟨\.(and|or), \[([\d, ]+)\]⟩", re.search(r"^def witnessCircuit.*$", ref, re.M).group(0))]
    ident, s = build("L-meta-124090", TT, L, wit, tpl)
    assert ident == TID
    sp = lambda x: re.findall(r"^theorem p_\d+(?:_s\d+)? : .*$", x, re.M)
    assert sorted(sp(s)) == sorted(sp(ref)), "tree statements differ from 134376"
    print("sixval_gen demo ok: 134376's tree (%d nodes, every p_i / p_i_sj statement) rebuilt" % len(tr))

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
