#!/usr/bin/env python3
"""onenot16_64.py: one-NOT positive "saves nothing" on 8 vertices at M = 16, on the light 64-point shape (nickdwhite's #60314,
the one onenot_sol_gen.main15_64 regenerates at M = 15) with foudress's M = 16 layer (open-goat/pequalnp-proofs#66990, L-meta-51890):
the root is proved at 15 for every t, then lifted to 16 by one check at t = 1 only (proot_1), sound because a circuit with one
NOT gate has t <= nc gates <= 1 (bridge_not2). ~22 decide +kernel in all, no cubes.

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

def render(tpl, E, lit, sid, gates, rt):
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
    src = render(tpl, E, lit, sid, gates, rt)
    if len(src.encode()) > 512 * 1024: print("over 512 KiB", file=sys.stderr); sys.exit(2)
    open(outp, "w", encoding="utf-8").write(src)
    print("wrote %s: %d bytes, %d bounds" % (outp, len(src.encode()), len(rt)))

if __name__ == "__main__":
    main()
