#!/usr/bin/env python3
"""onenot16_64.py: one-NOT positive "saves nothing" on 8 vertices at M = 16, on the light 64-point shape (nickdwhite's #60314,
the one onenot_sol_gen.main15_64 regenerates at M = 15) with foudress's M = 16 layer (open-goat/pequalnp-proofs#66990, L-meta-51890):
the root is proved at 15 for every t, then lifted to 16 by one check at t = 1 only (proot_1), sound because a circuit with one
NOT gate has t <= nc gates <= 1 (bridge_not2). ~22 decide +kernel in all, no cubes.

PARKED (Harness4 2026-11-29): the template does NOT type-check. `iroot_pos1`'s `imp_of_live (L := 16)` needs the engine's
`hL : L ≤ 15`, and 15 is structural there (budgets packed in 5-bit fields: `16 + b j - cnt`, `b j ≤ 15`), so `by norm_num`
is left with False (error at #66990's line 3782 in every isolated compile that reaches it). Also > 60 GB unsharded on the box;
sharding root_0/1/2 and proot_1 (SHARD) gets root_1 to 11.4 GB / 10:46 and root_2 to 8.6 GB but root_0 / proot_1 stay > 16 GB
at 8-key blocks. Do not wire into autosolve. An M = 16 64-point engine needs 6-bit packing (the 53126 engine has `L ≤ 16`).

usage: onenot16_64.py <lease.json | merged.lean> <out.lean> --tpl <template.lean> [--gates JSON] [--rt-from file.lean]
Per unit: instance (onenot_sol_gen.instance(E), 64 smallest true points) as bigNat_0..11, NN, segs; bound lists c0 (|Z| = 3),
c1 (pairs), c2 (single vertices) in descending Z, each closed by one okE check; graph (f, EF, the literal); witness onWit.
Bounds: --rt-from (tests) or exact liveg of G - Z (onenot_sol_gen.liveg).
"""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import onenot_sol_gen as osg

def graph(src):
    lit = re.search(r"\(\[([\d, ]+)\] : List ℕ\)", src).group(1)
    L = [int(x) for x in lit.split(",")]
    return "[%s]" % lit, [(L[2 * k], L[2 * k + 1]) for k in range(len(L) // 2)]

def instance(E):
    """onenot_sol_gen.instance(E, "true64") without the (minimal t, maximal false point) pairs: separating pairs = every
    (t, t - one bit) and (t, 0) for a minimal t; bit for bit foudress's L_meta_51890 (NN = 382 there, 670 with the max pairs)"""
    N = 8; R = 1 << N; tv = lambda a: any(a >> i & 1 and a >> j & 1 for i, j in E)
    ones = [a for a in range(R) if tv(a)]
    mins = [a for a in ones if all(not tv(a ^ (1 << i)) for i in range(N) if a >> i & 1)]
    P = set()
    for t in ones:
        P |= {(t, t ^ (1 << i)) for i in range(N) if t >> i & 1 and not tv(t ^ (1 << i))}
        if t in mins: P.add((t, 0))
    co = [(r, 0, "") for r in ones[:64]]
    for t in sorted({t for t, _ in P}):
        co += [(t, f, "A") for (u, f) in sorted(P) if u == t]; co.append((0, 0, "x"))
    for f in sorted({f for _, f in P}):
        co += [(t, f, "A") for (t, h) in sorted(P, key=lambda p: (p[1], p[0])) if h == f]; co.append((0, 0, "y"))
    NN = len(co); bits = lambda cond: sum(1 << c for c, x in enumerate(co) if cond(x))
    sp = lambda fl, start: list(zip([start] + [c for c, x in enumerate(co) if x[2] == fl][:-1], [c for c, x in enumerate(co) if x[2] == fl]))
    segX = sp("x", 63); AA = bits(lambda x: x[2] == "A")
    return dict(NN=NN, AA=AA, HX=bits(lambda x: x[2] == "x"), HY=bits(lambda x: x[2] == "y"), TG=AA | bits(lambda x: x[2] == "" and tv(x[0])),
                raw=[sum(((a >> i & 1) << c) | ((b >> i & 1) << (NN + c)) for c, (a, b, _) in enumerate(co)) for i in range(N)],
                segX=segX, segY=sp("y", segX[-1][1]))

OPT = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

def blocks(w, MM=214):   # key blocks of width w covering 0..MM-1, the last carries flag 1 (mFull needs one)
    b = [((((1 << w) - 1) << s) & ((1 << MM) - 1), 0) for s in range(0, MM, w)]
    b[-1] = (b[-1][0], 1); return b

def shard(src, name, w):
    """theorem `name` : chk [] rt 0 K t FF 1 = false (one check over all first-gate keys) -> one check per key block, the
    mFull cover and `name`_x : ∃ M, ..., used where the proof had `one name` (as the merged 39549's proot_1_x)"""
    m = re.search(r"^theorem %s : chk \[\] rt 0 (\d+) (\d+) FF 1 = false := by decide \+kernel$" % name, src, re.M)
    K, t = int(m.group(1)), int(m.group(2)); B = blocks(w); L = "[%s]" % ", ".join("(0x%x, %d)" % b for b in B)
    o = [("theorem %s_%d : chk [] rt 0 %d %d 0x%x %d = false := by decide +kernel" % (name, i, K, t, mk, f)) for i, (mk, f) in enumerate(B)]
    o = ("\n" + OPT).join(o) + "\n" + OPT + "theorem %s_f : mFull %s = true := by decide +kernel\n" % (name, L)
    o += ("lemma %s_x : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 %d %d p.1 p.2 = false := by\n"
          "  refine ⟨%s, %s_f, fun p hp => ?_⟩\n  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n"
          "  rcases hp with %s\n%s" % (name, K, t, L, name, " | ".join(["h"] * len(B)), "\n".join("  · subst h; exact %s_%d" % (name, i) for i in range(len(B)))))
    src = src[:m.start()] + o + src[m.end():]
    assert src.count("one %s)" % name) + src.count("one %s\n" % name) == 1, name
    return src.replace("one %s)" % name, "%s_x)" % name).replace("one %s\n" % name, "%s_x\n" % name)

SHARD = {"root_0": 8, "root_1": 8, "root_2": 27, "proot_1": 8}   # 51890: whole root_0 / root_1 / proot_1 > 20 GB, root_2 12.4 GB

def render(tpl, E, lit, sid, gates, rt, sh=SHARD):
    src = tpl
    old = re.search(r"^namespace PEqualNP\.Outside\.(L_meta_\d+)$", src, re.M).group(1)
    oldlit = re.search(r"decide \(∃ i < \((\[[\d, ]+\]) : List ℕ\)", src).group(1)
    src = src.replace(oldlit, lit).replace(old, sid)
    I = instance(E)
    def sub(pat, new):
        nonlocal src
        assert len(re.findall(pat, src, re.M)) == 1, pat
        src = re.sub(pat, lambda _: new, src, flags=re.M)
    for k, v in enumerate([I["AA"], I["HX"], I["HY"]] + I["raw"] + [I["TG"]]): sub(r"^def bigNat_%d : Nat := .*$" % k, "def bigNat_%d : Nat := 0x%x" % (k, v))
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % str(I["segX"]))
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % str(I["segY"]))
    for c, k in ((0, 3), (1, 2), (2, 1)):
        sub(r"^def c%d : List \(ℕ × ℕ\) := .*$" % c, "def c%d : List (ℕ × ℕ) := [%s]" % (c, ", ".join(
            "(%d, %d)" % (Z, rt[Z]) for Z in sorted(rt, reverse=True) if bin(Z).count("1") == k)))
    sub(r"^def f \(x : Fin 8 → Bool\) : Bool := .*$", "def f (x : Fin 8 → Bool) : Bool := " + " || ".join("(x %d && x %d)" % e for e in E))
    sub(r"^def EF : ℕ := .*$", "def EF : ℕ := " + " ||| ".join("(rawP.getD %d 0 &&& rawP.getD %d 0)" % e for e in E))
    sub(r"^def onWit : List Gate := .*$", "def onWit : List Gate := [%s]" % ", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates))
    for n, w in (sh or {}).items(): src = shard(src, n, w)
    return src

def main():
    a = sys.argv[1:]; inp, outp = a[0], a[1]
    tpl = open(a[a.index("--tpl") + 1], encoding="utf-8").read()
    if inp.endswith(".lean"):   # a merged / PR file: its graph, witness, id (tests)
        s = open(inp, encoding="utf-8").read(); sid = re.search(r"^namespace PEqualNP\.Outside\.(L_meta_\d+)$", s, re.M).group(1)
        gates = [(o, int(x), int(y)) for o, x, y in re.findall(r"⟨\.(and|or|not), \[(\d+), (\d+)\]⟩", re.search(r"^def onWit .*$", s, re.M).group(0))]
    else:
        g = json.load(open(inp))["gap"]; s = g["statement"]; sid = g["id"].replace("-", "_")
        gates = [tuple(x) for x in json.loads(a[a.index("--gates") + 1])] if "--gates" in a else None
    lit, E = graph(s)
    if gates is None:
        gates = osg.lsg_witness(E, 16, 60)
        if not gates: print("no 16-gate AND/OR witness from lsg", file=sys.stderr); sys.exit(2)
    if "--rt-from" in a:
        r = open(a[a.index("--rt-from") + 1], encoding="utf-8").read()
        rt = {int(z): int(l) for c in (0, 1, 2) for z, l in re.findall(r"\((\d+), (\d+)\)", re.search(r"^def c%d : List \(ℕ × ℕ\) := (.*)$" % c, r, re.M).group(1))}
    else:
        rt = {}
        for Z in range(1, 256):
            sub = [e for e in E if not (Z >> e[0] & 1 or Z >> e[1] & 1)]
            if bin(Z).count("1") <= 3 and sub: rt[Z] = osg.liveg(sub)[0]
    src = render(tpl, E, lit, sid, gates, rt, {} if "--no-shard" in a else SHARD)
    if len(src.encode()) > 512 * 1024: print("over 512 KiB", file=sys.stderr); sys.exit(2)
    open(outp, "w", encoding="utf-8").write(src)
    print("wrote %s: %d bytes, %d bounds" % (outp, len(src.encode()), len(rt)))

if __name__ == "__main__":
    main()
