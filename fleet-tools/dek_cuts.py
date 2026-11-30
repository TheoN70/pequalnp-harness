#!/usr/bin/env python3
"""dek_cuts.py: memo cuts for one heavy key of a Dekelsb Table 2 M >= 14 root check, in Dekelsb's own two-level shape
(merged L_meta_48533: bs1cuts0/1/2, bs1leaf*, bs1c0run_eq), computed with the Python port dek_engine.py:
  the root's top-level call(s) of the first runner `look1 13 13` at (12, t, z, v) are cut; each is proved by one unfolding
  step `nextFirst p q` with p = plain runner (look 13) and q = first runner (look1 13 12) wrapped in cuts at their heavy child
  calls; every child cut is its own `decide +kernel` leaf. Only time / memory change: soundness is cutAt_eq + rootCached_self.

usage: python3 -I dek_cuts.py <plain.lean> <out.lean> --gm gm1 --key 19 [--thr 0.3]
  plain.lean: a Dekelsb file without its bs* blocks (gcheck lemmas proved by plain decide), as made for 48533's experiment.
  Replaces the cover entry holding `key` by (entry without the key, key alone); the key-alone check goes through our cuts.
"""
import re, sys, time
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.realpath(__file__)))
import dek_engine as de

OPT = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

def next_first(E, l, m, g, p, q, k, t, z, v):   # nextFirst_bs1 p q k t z v
    if len(v) <= 1: return True
    return E.tst(t > 0, l, de.sub(k + 1, t), v, lambda y:
        E.nodeO(E.max0(v), lambda zz: (lambda vv: q(de.sub(k, 1), t, zz, vv)), t > 0, l, m, g, de.sub(de.sub(k, t), y), len(v), z, v, E.pairsS)
        or E.mv(p, l, m, g, k, t, z, v, y))

def main(a):
    plainp, outp = a[0], a[1]
    gm = a[a.index("--gm") + 1]; key = int(a[a.index("--key") + 1]); thr = float(a[a.index("--thr") + 1]) if "--thr" in a else 0.3
    D = de.load(plainp); E = D["E"]; src = D["src"]
    table1 = [e for e in D["cut3"] if e[0] != 0]
    l, m = D["lz"](0), D["mz"](0); g = de.pL([16] * len(table1)); K = 13
    R = de.Root(D, D["MM"]); H = 1 << key
    tops = []
    def wrap(kind, f):
        def h(k, t, z, v):
            r = f(k, t, z, v)
            if kind == "first": tops.append((k, t, z, list(v), r))
            return r
        return h
    assert R.chk(table1, 0, K, 1, H, 0, runner_wrap=wrap) is False, "the key's check is not false in the port"
    plain = E.look(l, m, g, K); first12 = E.look1(l, m, g, K, 12)
    cutsP, cutsQ, topcuts = [], [], []
    for (k, t, z, v, r) in tops:
        rec = []
        def rp(kind, f):
            def h(kk, tt, zz, vv):
                t0 = time.time(); res = f(kk, tt, zz, vv); rec.append((time.time() - t0, kind, kk, tt, zz, list(vv), res)); return res
            return h
        t0 = time.time()
        assert next_first(E, l, m, g, rp("P", plain), rp("Q", first12), k, t, z, v) is False
        heavy = [x for x in rec if x[0] >= thr and x[6] is False]
        print("top (%d,%d) %.1fs: %d child calls, %d cut (>= %.2fs, %.1fs)" % (k, t, time.time() - t0, len(rec), len(heavy), thr, sum(x[0] for x in heavy)), file=sys.stderr)
        for x in heavy: (cutsP if x[1] == "P" else cutsQ).append(x[2:6])
        topcuts.append((k, t, z, v))
    # dedupe cuts (same call twice)
    key_of = lambda c: (c[0], c[1], c[2], tuple((w.s, w.a, w.b, w.c, w.r) for w in c[3]))
    dd = lambda L: list({key_of(c): c for c in L}.values())
    cutsP, cutsQ, topcuts = dd(cutsP), dd(cutsQ), dd(topcuts)
    wires = {}
    def wn(w):
        k_ = (w.s, w.a, w.b, w.c, w.r)
        if k_ not in wires: wires[k_] = "hzw%d" % len(wires)
        return wires[k_]
    def call(r, c): return "%s %d %d (0x%x) [%s]" % (r, c[0], c[1], c[2], ", ".join(wn(w) for w in c[3]))
    def cutdef(name, base, cuts):
        body = base
        for c in cuts: body = "(cutAt %s %d %d (0x%x) [%s])" % (body, c[0], c[1], c[2], ", ".join(wn(w) for w in c[3]))
        return body
    o = ["namespace BinarySearch", "def hzGuard : ℕ := pL (table1.map fun _ => 16)",
         "noncomputable def hzNext (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=\n  Bool.rec (motive := fun _ => Bool)\n"
         "    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>\n      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) hzGuard k t z v y) true\n"
         "        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) hzGuard (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))\n    true (Nat.ble v.length 1)",
         "noncomputable def hzPlain : Runner := look (lz 0) (mz 0) hzGuard 13",
         "noncomputable def hzFirst12 : Runner := look1 (lz 0) (mz 0) hzGuard 13 12",
         "noncomputable def hzFirst13 : Runner := look1 (lz 0) (mz 0) hzGuard 13 13"]
    leaves = []
    for i, c in enumerate(cutsP): leaves.append(OPT + "theorem hzleafP%d : %s = false := by\n  decide +kernel" % (i, call("hzPlain", c)))
    for i, c in enumerate(cutsQ): leaves.append(OPT + "theorem hzleafQ%d : %s = false := by\n  decide +kernel" % (i, call("hzFirst12", c)))
    body = list(leaves)   # wire defs go first (built while writing the calls)
    for nm, base, cuts, pre in (("hzcutsP", "hzPlain", cutsP, "hzleafP"), ("hzcutsQ", "hzFirst12", cutsQ, "hzleafQ")):
        body.append("noncomputable def %s : Runner := %s" % (nm, cutdef(nm, base, cuts)))
        body.append("lemma %s_eq : %s = %s := by\n  simp only [%s%s]" % (nm, nm, base, nm, "".join(", cutAt_eq %s%d" % (pre, i) for i in range(len(cuts)))) if cuts
                    else "lemma %s_eq : %s = %s := rfl" % (nm, nm, base))
    rw = ", ".join(x for x, c in (("← hzcutsP_eq", cutsP), ("← hzcutsQ_eq", cutsQ)) if c)
    for j, c in enumerate(topcuts):
        body.append(OPT + "theorem hztop%d : %s = false := by\n  change %s = false\n%s  decide +kernel"
                    % (j, call("hzFirst13", c), call("hzNext hzPlain hzFirst12", c), ("  rewrite [%s]\n" % rw) if rw else ""))
    body.append("noncomputable def hzcutsT : Runner := %s" % cutdef("hzcutsT", "hzFirst13", topcuts))
    body.append("lemma hzcutsT_eq : hzcutsT = hzFirst13 := by\n  simp only [hzcutsT%s]" % "".join(", cutAt_eq hztop%d" % j for j in range(len(topcuts))))
    body.append("noncomputable def hzrun (H ph : ℕ) : Bool := rootCached hzPlain hzcutsT [] table1 0 13 1 H ph")
    body.append("lemma hzrun_eq (H ph : ℕ) : hzrun H ph = chk [] table1 0 13 1 H ph := by\n  unfold hzrun\n  rewrite [hzcutsT_eq]\n  exact rootCached_self [] table1 0 13 1 H ph")
    body.append("end BinarySearch")
    wdefs = ["def %s : W := ⟨0x%x, 0x%x, 0x%x, 0x%x, %d⟩" % (n, *k_) for k_, n in wires.items()]
    block = "\n".join(o[:1] + wdefs + o[1:] + body)
    # split the cover entry holding the key, route the key alone through hzrun
    mgm = re.search(r"^def %s : List \(ℕ × ℕ\) := \[(.*)\]$" % gm, src, re.M)
    ents = re.findall(r"\((0x[0-9a-f]+),(\d)\)", mgm.group(1)); idx = next(i for i, (h, p) in enumerate(ents) if int(h, 16) >> key & 1)
    Hold = int(ents[idx][0], 16); Hrest = Hold & ~H; grade = gm[2:]
    # the entry's lemma is found by its mask (an earlier cut in the same file shifts the entry positions)
    mline = re.search(r"^(?:set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n)?lemma (gcheck%sp\w+) : BinarySearch\.chk \[\] (\S+) 0 (\d+) (\d+) 0x%x 0 = false := by decide \+kernel$" % (grade, Hold), src, re.M)
    assert mline, "no gcheck%s lemma for 0x%x" % (grade, Hold)
    gname, tab, KK, tt = mline.group(1), mline.group(2), mline.group(3), mline.group(4)
    newl = ((OPT + "lemma %sr : BinarySearch.chk [] %s 0 %s %s 0x%x 0 = false := by decide +kernel\n" % (gname, tab, KK, tt, Hrest) if Hrest else "") + block + "\n" + OPT +
            "lemma %sz : BinarySearch.chk [] %s 0 %s %s 0x%x 0 = false := (BinarySearch.hzrun_eq 0x%x 0).symm.trans (by decide +kernel)" % (gname, tab, KK, tt, H, H))
    # names per key (hk<key>...), so several keys can be cut in one file; only generated names carry a suffix after "hz"
    newl = re.sub(r"\bhz(?=[A-Za-z0-9_])", "hk%d" % key, newl)
    src = src[:mline.start()] + newl + src[mline.end():]
    ents2 = ents[:idx] + ([("0x%x" % Hrest, "0")] if Hrest else []) + [("0x%x" % H, "0")] + ents[idx + 1:]   # a key alone: no empty rest
    src = src.replace(mgm.group(0), "def %s : List (ℕ × ℕ) := [%s]" % (gm, ", ".join("(%s,%s)" % e for e in ents2)))
    mc = re.search(r"(lemma checked%s : .*?\n  rcases hp with )([h |]+)\n((?:  · subst h; exact \S+\n)+)" % grade, src, re.S)
    lines = mc.group(3).splitlines(); assert lines[idx] == "  · subst h; exact %s" % gname, (lines[idx], gname)
    lines[idx:idx + 1] = (["  · subst h; exact %sr" % gname] if Hrest else []) + ["  · subst h; exact %sz" % gname]
    src = src[:mc.start()] + mc.group(1) + " | ".join(["h"] * len(lines)) + "\n" + "\n".join(lines) + "\n" + src[mc.end():]
    open(outp, "w", encoding="utf-8").write(src)
    print("%s: %d bytes; key %d: %d top cuts, %d plain + %d first leaves, %d wires" % (outp, len(src.encode()), key, len(topcuts), len(cutsP), len(cutsQ), len(wires)))

if __name__ == "__main__":
    main(sys.argv[1:])
