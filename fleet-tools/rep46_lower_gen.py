#!/usr/bin/env python3
"""rep46_lower_gen.py: `¬ RepSizeAtMost` for a 4x6 one-a-side mask (refute side), on Hemmurs' merged L_meta_60536 (#64810).
  python3 -I fleet-tools/rep46_lower_gen.py <lease.json> [-o out.lean] [--big]   lease of the unit or of its negation; k >= 11 needs --big
  python3 -I fleet-tools/rep46_lower_gen.py --demo                       regenerates 60536 and 60540 byte for byte
Data-only template (12 merged siblings L_meta_60536..60553 differ only here): the 10 vertex words (bigNat_2..11, 256 bits:
bit i = the true cell of pair i, bit 128+i = its false cell), cellU / cellV (the cell of each of the 256 positions), the mask.
Pairs (true cell, false cell): those sharing a row or a column first, then the others, each in row-major order of
(true cell, false cell), cut to 128 (the engine's width). Bound k: only k = 11 is merged; other k substituted, untested.
Exit 0 written, 3 not this family. The theorem is the lease's statement (a positive lease: its negation, under the same name).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
CLONE = os.path.join(HERE, "..", "..", "pequalnp-proofs")
TPL, TPL_ID, TPL_MASK, TPL_K = "lean/PEqualNP/Outside/L_meta_60536.lean", "L_meta_60536", 816687, 11
STMT = re.compile(r"¬\s*\(?\s*PEqualNP\.Represents\.RepSizeAtMost \(fun \(u : Fin 4\) \(v : Fin 6\) => \((\d+) : ℕ\)\.testBit "
                  r"\(6 \* u\.val \+ v\.val\)\)\s+(\d+)\s*\)?")

def big(x):   # the template's numeral: 64-bit limbs, most significant first, nested Nat.lor / Nat.shiftLeft
    limbs = []
    while True:
        limbs.insert(0, x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    s = hex(limbs[0])
    for l in limbs[1:]: s = "Nat.lor (Nat.shiftLeft (%s) 64) %s" % (s, hex(l))
    return s

def tables(mask):
    cell = [(u, v) for u in range(4) for v in range(6)]
    T = [c for c in cell if mask >> (6 * c[0] + c[1]) & 1]; F = [c for c in cell if not mask >> (6 * c[0] + c[1]) & 1]
    near = [(t, f) for t in T for f in F if t[0] == f[0] or t[1] == f[1]]
    prs = (near + [(t, f) for t in T for f in F if t[0] != f[0] and t[1] != f[1]])[:128]
    if not prs: sys.exit("mask %d: constant on the 24 cells" % mask)
    prs = (prs * 128)[:128]   # ponytail: < 128 pairs (|T|*|F| < 128) repeats them; sound, never seen merged
    pos = [t for t, _ in prs] + [f for _, f in prs]
    words = [sum(1 << k for k, (u, v) in enumerate(pos) if (u == j if j < 4 else v == j - 4)) for j in range(10)]
    return words, [u for u, _ in pos], [v for _, v in pos]

def generate(mask, k, ident, stmt, tpl):
    s = tpl
    def rep(old, new, n):
        nonlocal s; assert s.count(old) == n, (old, s.count(old)); s = s.replace(old, new)
    words, U, V = tables(mask)
    for j, w in enumerate(words):
        s, n = re.subn(r"^def bigNat_%d : Nat := .*$" % (j + 2), lambda _: "def bigNat_%d : Nat := %s" % (j + 2, big(w)), s, flags=re.M); assert n == 1
    s, n = re.subn(r"^def cellU : List ℕ := \[.*\]$", lambda _: "def cellU : List ℕ := %s" % U, s, flags=re.M); assert n == 1
    s, n = re.subn(r"^def cellV : List ℕ := \[.*\]$", lambda _: "def cellV : List ℕ := %s" % V, s, flags=re.M); assert n == 1
    tail = s.index("-- No build of")
    head, s = s[:tail], s[tail:]
    rep("-- No build of %d steps" % TPL_K, "-- No build of %d steps" % k, 1)
    rep("(rootsN (%d + 1)" % (TPL_K - 1), "(rootsN (%d + 1)" % (k - 1), 1)
    rep("(allKids %d " % (TPL_K - 1), "(allKids %d " % (k - 1), 1); rep("(dead %d)" % (TPL_K - 1), "(dead %d)" % (k - 1), 1)
    rep("RepSizeAtMost graph %d :=" % TPL_K, "RepSizeAtMost graph %d :=" % k, 1)
    rep("no_rep %d (refute %d " % (TPL_K, TPL_K - 1), "no_rep %d (refute %d " % (k, k - 1), 1)
    s = head + s
    rep("(%d : ℕ).testBit" % TPL_MASK, "(%d : ℕ).testBit" % mask, 2)
    last = s.index("theorem PEqualNP.Outside.%s :" % TPL_ID)
    s = s[:last] + "theorem PEqualNP.Outside.%s : %s :=\n  PEqualNP.Outside.%s.main\n" % (TPL_ID, stmt, TPL_ID)
    rep(TPL_ID, ident, 4)
    return s

def template():
    return subprocess.run(["git", "-C", CLONE, "show", "upstream/main:" + TPL], capture_output=True, text=True, check=True).stdout

def main(a):
    if a == ["--demo"]:
        ok = True
        for i, M in ((60536, 816687), (60540, 837095)):
            want = subprocess.run(["git", "-C", CLONE, "show", "upstream/main:lean/PEqualNP/Outside/L_meta_%d.lean" % i],
                                  capture_output=True, text=True, check=True).stdout
            st = "¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (%d : ℕ).testBit (6 * u.val + v.val)) 11)" % M
            ok &= generate(M, 11, "L_meta_%d" % i, st, template()) == want
        print("rep46_lower_gen demo", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
    out = a[a.index("-o") + 1] if "-o" in a else None
    g = json.load(open(a[0]))["gap"]; st = g["statement"].strip()
    if not st.startswith("¬"): st = "¬ (" + st + ")"   # the positive unit (refuted): its negation
    m = STMT.fullmatch(st)
    if not m or not g["module"].startswith("PEqualNP.Outside."): print("not a 4x6 RepSizeAtMost statement", file=sys.stderr); sys.exit(3)
    if int(m[2]) > 10 and "--big" not in a:   # box 2026-11-29: k=9 3.8 GB / 32 s, k=10 7.8-10.5 GB / 2 min, k=11 24.6 GB / 5 min
        print("k = %s: the compile peaks ~25 GB, over the local 20G fleet slice (--big to write it anyway)" % m[2], file=sys.stderr); sys.exit(3)
    text = generate(int(m[1]), int(m[2]), g["module"].rsplit(".", 1)[1], st, template())
    if out: open(out, "w").write(text); print("%s: %d bytes" % (out, len(text.encode())), file=sys.stderr)
    else: sys.stdout.write(text)

if __name__ == "__main__":
    main(sys.argv[1:])
