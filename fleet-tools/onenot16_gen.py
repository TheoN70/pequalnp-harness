#!/usr/bin/env python3
"""onenot16_gen.py: one-NOT positive "saves nothing" on 8 vertices at M = 16 (ONENOT_M=15: M = 15, Harness2 2026-11-29), on NlkIas9's merged L_meta_53126 engine
(open-goat/pequalnp-proofs#?, 54 merged files at M = 16 share it; 92 at M = 15, 9 at M = 14).

usage: onenot16_gen.py <lease.json | merged.lean> <out.lean> [--gates JSON] [--rt-from merged.lean] [--tpl merged.lean]
  --rt-from: take the restriction bounds of a merged file (tests); else they come from --rt JSON {Z: L} or liveg.
The engine (everything before `def P5`) is copied verbatim; only the instance (onenot_sol_gen.instance(E, "all",
drop1x=True): bit for bit 53126's), graph, witness and the tail are regenerated. The tail is our own grammar, sound by
construction (every helper list only holds proven entries), not NlkIas9's private choices:
  level k = 4..2: p_Z by imp_okEG1 on pr P(k+1) Z, g_Z by checkedGrade on G(k+1) (or gradeWeak at L-1 when FORM says so);
  level 1: a single vertex whose bound a superset already has takes that one superset (instant); else every superset;
  root: baseFloor on P1/G1, rejectMinimum on G1 with the 214 first-gate keys cut into blocks (mFull cover).
"""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import onenot_sol_gen as osg

TPL = "L_meta_53126"
M = int(os.environ.get("ONENOT_M", "16"))   # Harness2 2026-11-29: M = 15 on the same engine (floor M-1); 16 = unchanged output
OPT = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

def graph(src):
    lit = re.search(r"\(\[([\d, ]+)\] : List ℕ\)", src).group(1)
    L = [int(x) for x in lit.split(",")]
    return "[%s]" % lit, [(L[2 * k], L[2 * k + 1]) for k in range(len(L) // 2)]

def zs(E):
    sub = lambda Z: [e for e in E if not (Z >> e[0] & 1 or Z >> e[1] & 1)]
    return {k: [Z for Z in range(1, 256) if bin(Z).count("1") == k and sub(Z)] for k in range(1, 5)}

def lst(es): return "[%s]" % ", ".join("(%d, %d)" % e for e in es)
def chain(f, names, base): return "".join("%s %s (" % (f, n) for n in names) + base + ")" * len(names)

def cases(name, chk, blocks):   # one decide per block + the mFull cover + the ∀ lemma, as 52298's p0Cases16 / gCases16
    o = [OPT + "lemma %s_%d : %s (0x%x,%d) = true := by decide +kernel" % (name, i, chk, m, f) for i, (m, f) in enumerate(blocks)]
    o.append("def %sCases : List (ℕ × ℕ) := [%s]" % (name, ", ".join("(0x%x,%d)" % b for b in blocks)))
    o.append(OPT + "lemma %sCover : mFull %sCases = true := by decide +kernel" % (name, name))
    o.append("lemma %sAll : ∀ p ∈ %sCases, %s p = true := by\n  intro p hp\n  simp only [%sCases, List.mem_cons, List.not_mem_nil, or_false] at hp\n"
             "  rcases hp with %s\n%s" % (name, name, chk, name, " | ".join(["rfl"] * len(blocks)), "\n".join("  · exact %s_%d" % (name, i) for i in range(len(blocks)))))
    return "\n".join(o)

def cube_imp(head, z, L, Q, Q1, pre, tpre, chk, w=8, tw=None):
    """`head` (an Imp [] z L lemma) by imp_of_g1, 52298's p_16 / baseFloor shape: t = 0 cut into key blocks of w, every other
    t one whole check, except the t in tw ({t: width}) cut into blocks too (51890's baseFloor: t = 1 whole ran past 15 min)"""
    tw = {0: w, **(tw or {})}
    def ck(t): return ("BinarySearch.chk", Q1) if t == 1 else ("chk", Q)
    o = []
    for t in sorted(tw):
        nm, cp = (chk, pre) if t == 0 else ("%sT%d" % (chk, t), "%sT%d" % (pre, t))
        o += ["noncomputable def %s (p : ℕ × ℕ) : Bool := !%s [] (%s) %d %d %d p.1 p.2" % ((nm,) + ck(t) + (z, L - 1, t)), cases(cp, nm, blocks6(w=tw[t]))]
    for t in range(1, L):
        if t not in tw: o.append(OPT + "lemma %s_%d : %s [] (%s) %d %d %d FF 1 = false := by decide +kernel" % ((tpre, t) + ck(t) + (z, L - 1, t)))
    o.append(OPT + "lemma %s : Imp [] %d %d := by\n  refine imp_of_g1 (Q := %s) (Q1 := %s) (Z := %d) (L := %d) (by decide +kernel) (by decide +kernel) (by decide)\n"
             "    %sok %sok (Or.inr fun t ht => ?_)\n  interval_cases t" % (head, z, L, Q, Q1, z, L, Q, Q1))
    for t in range(0, L):
        sh = "" if t == 1 else "show (%d : ℕ) ≠ 1 by decide, " % t
        if t in tw:
            nm, cp = (chk, pre) if t == 0 else ("%sT%d" % (chk, t), "%sT%d" % (pre, t))
            o.append("  · simp only [%s↓reduceIte]; exact ⟨%sCases, %sCover, fun p hp => by simpa only [%s, Bool.not_eq_true'] using %sAll p hp⟩" % (sh, cp, cp, nm, cp))
        else:
            o.append("  · simp only [%s↓reduceIte]; exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact %s_%d⟩" % (sh, tpre, t))
    return "\n".join(o) + "\n"

def cube_p(z, L, w=8): return cube_imp("p_%d" % z, z, L, "qP_%d" % z, "qPG_%d" % z, "p0P%d" % z, "pT%d" % z, "p0Chk%d" % z, w)

def cube_g(z, L, w=8):
    return "\n".join([
        "noncomputable def testGrade%d (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] (qG_%d) %d %d 1 p.1 p.2" % (z, z, z, L),
        cases("gP%d" % z, "testGrade%d" % z, blocks6(w=w)),
        OPT + "lemma strong%d (floor : Imp [] %d %d) (prior : ∀ e ∈ qG_%d, HasGrade 1 e) : HasGrade 1 (%d,%d) := by\n"
        "  apply gradeFromFloor (t := 1) floor (by decide +kernel) (by decide +kernel)\n  intro S sw hl\n"
        "  refine BinarySearch.rejectMinimum (Q := qG_%d) (L := %d) (by decide +kernel) (by decide) (by decide) ?_ sw hl floor gP%dCases gP%dCover ?_\n"
        "  · intro e he\n    exact prior e he\n  · intro e he\n    have h := gP%dAll e he\n    simpa only [testGrade%d, Bool.not_eq_true'] using h"
        % (z, z, L, z, z, L, z, L + 1, z, z, z, z),
        "lemma g_%d : HasGrade 1 (%d,%d) := strong%d p_%d qG_%dok\n" % (z, z, L, z, z, z)])

def tail(E, rt, gw, blocks, cube=frozenset()):   # cube: single vertices written in the cube form; 0 in cube: baseFloor too
    """rt: {Z: L} (Z absent = dropped); gw: set of Z whose g_Z is gradeWeak (bound L-1); blocks: [(mask, flag)] root cover"""
    Z = {k: [z for z in v if z in rt] for k, v in zs(E).items()}
    gl = lambda z: rt[z] - (z in gw)
    out = ["def P5 : List (ℕ × ℕ) := []", "def G5 : List (ℕ × ℕ) := []",
           "lemma P5ok : ∀ e ∈ P5, Imp [] e.1 e.2 := by simp [P5]", "lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]", ""]
    def level(k):
        for z in Z[k]:
            out.append(OPT + "lemma p_%d : Imp [] %d %d :=\n  imp_okEG1 (e := (%d,%d)) (Q := pr P%d %d) (Q1 := pr G%d %d) (by decide +kernel)\n"
                       "    (fun e he => P%dok e (List.mem_of_mem_filter he)) (fun e he => G%dok e (List.mem_of_mem_filter he))\n"
                       % (z, z, rt[z], z, rt[z], k + 1, z, k + 1, z, k + 1, k + 1))
            if z in gw: out.append("lemma g_%d : HasGrade 1 (%d,%d) := gradeWeak (t := 1) p_%d\n" % (z, z, gl(z), z))
            else: out.append(OPT + "lemma g_%d : HasGrade 1 (%d,%d) :=\n  checkedGrade (before := G%d) (e := (%d,%d)) p_%d\n"
                             "    (fun e he => by simpa [gradedRow] using G%dok e he) (by decide +kernel)\n" % (z, z, gl(z), k + 1, z, gl(z), z, k + 1))
    def lists(k, extra=""):
        out.append("def P%d : List (ℕ × ℕ) := %s ++ P%d" % (k, lst((z, rt[z]) for z in Z[k]), k + 1))
        out.append(OPT + "lemma P%dok : ∀ e ∈ P%d, Imp [] e.1 e.2 := %s" % (k, k, chain("consFloor", ["p_%d" % z for z in Z[k]], "P%dok" % (k + 1))))
        out.append("def G%d : List (ℕ × ℕ) := %s ++ G%d" % (k, lst((z, gl(z)) for z in Z[k]), k + 1))
        out.append(OPT + "lemma G%dok : ∀ e ∈ G%d, HasGrade 1 e := %s\n" % (k, k, chain("consGrade", ["g_%d" % z for z in Z[k]], "G%dok" % (k + 1))))
    for k in (4, 3, 2): level(k); lists(k)
    for z in Z[1]:   # single vertices: supersets ordered by level, as 53126's qP_Z
        sup = [(w, rt[w]) for k in (2, 3, 4) for w in Z[k] if w & z == z]
        best = max((l for _, l in sup), default=-1)
        q = [next(e for e in sup if e[1] == best)] if best >= rt[z] else sup
        par = [e for e in sup if bin(e[0]).count("1") == 2]
        qg = [] if best >= rt[z] else [next((w, gl(w)) for w, l in par if l == max(l for _, l in par))]
        out.append("def qP_%d : List (ℕ × ℕ) := %s" % (z, lst(q)))
        out.append(OPT + "lemma qP_%dok : ∀ e ∈ qP_%d, Imp [] e.1 e.2 := %s" % (z, z, chain("consFloor", ["p_%d" % w for w, _ in q], "P5ok")))
        out.append("def qPG_%d : List (ℕ × ℕ) := %s" % (z, lst(qg)))
        out.append(("lemma qPG_%dok : ∀ e ∈ qPG_%d, HasGrade 1 e := by simp [qPG_%d]" % (z, z, z)) if not qg else
                   OPT + "lemma qPG_%dok : ∀ e ∈ qPG_%d, HasGrade 1 e := %s" % (z, z, chain("consGrade", ["g_%d" % w for w, _ in qg], "G5ok")))
        if best < rt[z] and z in cube:   # heavy single: NlkIas9's 52298 cube form (t = 0 cut into key blocks, other t whole)
            out.append(cube_p(z, rt[z]))
        else:
            out.append(OPT + "lemma p_%d : Imp [] %d %d :=\n  imp_okEG1 (e := (%d,%d)) (Q := qP_%d) (Q1 := qPG_%d) (by decide +kernel)\n    qP_%dok qPG_%dok\n"
                       % (z, z, rt[z], z, rt[z], z, z, z, z))
        if best < rt[z] and z in cube and z not in gw:
            gq = [(w, gl(w)) for w, _ in q]
            out.append("def qG_%d : List (ℕ × ℕ) := %s" % (z, lst(gq)))
            out.append(OPT + "lemma qG_%dok : ∀ e ∈ qG_%d, HasGrade 1 e := %s" % (z, z, chain("consGrade", ["g_%d" % w for w, _ in gq], "G5ok")))
            out.append(cube_g(z, rt[z]))
        elif z in gw or best >= rt[z]:
            gw.add(z); out.append("lemma g_%d : HasGrade 1 (%d,%d) := gradeWeak (t := 1) p_%d\n" % (z, z, gl(z), z))
        else:
            gq = [(w, gl(w)) for w, _ in q]
            out.append("def qG_%d : List (ℕ × ℕ) := %s" % (z, lst(gq)))
            out.append(OPT + "lemma qG_%dok : ∀ e ∈ qG_%d, HasGrade 1 e := %s" % (z, z, chain("consGrade", ["g_%d" % w for w, _ in gq], "G5ok")))
            out.append(OPT + "lemma g_%d : HasGrade 1 (%d,%d) :=\n  checkedGrade (before := qG_%d) (e := (%d,%d)) p_%d\n"
                       "    (fun e he => by simpa [gradedRow] using qG_%dok e he) (by decide +kernel)\n" % (z, z, gl(z), z, z, gl(z), z, z))
    lists(1)
    out.append("def basePAct : List (ℕ × ℕ) := P1\nlemma basePActok : ∀ e ∈ basePAct, Imp [] e.1 e.2 := P1ok")
    top = max(Z[1], key=lambda z: (gl(z), -z))
    out.append("def baseGAct : List (ℕ × ℕ) := %s" % lst([(top, gl(top))]))
    out.append(OPT + "lemma baseGActok : ∀ e ∈ baseGAct, HasGrade 1 e := consGrade g_%d (G5ok)" % top)
    out.append("def rootGAct : List (ℕ × ℕ) := G1\nlemma rootGActok : ∀ e ∈ rootGAct, HasGrade 1 e := G1ok\n")
    if 0 in cube: out.append(cube_imp("baseFloor", 0, M - 1, "basePAct", "baseGAct", "base0", "baseT", "baseChk0", *FLOOR_W))   # 52298's split floor
    else: out.append(OPT + "lemma baseFloor : Imp [] 0 %d :=\n  imp_okEG1 (e := (0,%d)) (Q := basePAct) (Q1 := baseGAct) (by decide +kernel)\n    basePActok baseGActok\n" % (M - 1, M - 1))
    out.append("noncomputable def rootCheck (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] (rootGAct) 0 %d 1 p.1 p.2\n" % (M - 1))
    for i, (m, f) in enumerate(blocks): out.append(OPT + "lemma case_%d : rootCheck (0x%x, %d) = true := by decide +kernel" % (i, m, f))
    out.append("def firstCases : List (ℕ × ℕ) := [%s]" % ", ".join("(0x%x, %d)" % b for b in blocks))
    out.append(OPT + "lemma casesCover : mFull firstCases = true := by decide +kernel")
    out.append("lemma allFirst : ∀ p ∈ firstCases, rootCheck p = true := by\n  intro p hp\n"
               "  simp only [firstCases, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with %s\n%s\n"
               % (" | ".join(["rfl"] * len(blocks)), "\n".join("  · exact case_%d" % i for i in range(len(blocks)))))
    return "\n".join(out)

def blocks6(MM=214, w=6):   # 53126's cover: w keys per case, the last one carries flag 1
    b = [((((1 << w) - 1) << s) & ((1 << MM) - 1), 0) for s in range(0, MM, w)]
    b[-1] = (b[-1][0], 1); return b

def render(tpl, E, lit, sid, gates, rt, gw, blocks, cube=frozenset()):
    eng, rest = tpl.split("\ndef P5 : List (ℕ × ℕ) := []\n", 1)
    end = rest[rest.index("lemma signedImpossible"):]
    if M != 16:   # 53126's end at another M: the floor size, the minimum, the circuit's size and output wire
        for o, n in (("(L := 16)", "(L := %d)" % M), ("16 ≤ gates.length", "%d ≤ gates.length" % M), ("⟨CC, 23,", "⟨CC, %d," % (7 + M))):
            assert end.count(o) == 1, o; end = end.replace(o, n)
    OL = re.search(r"decide \(∃ i < \((\[[\d, ]+\]) : List ℕ\)", tpl).group(1)
    OE = graph("([%s] : List ℕ)" % OL[1:-1])[1]
    src = eng + "\n" + tail(E, rt, set(gw), blocks, cube) + "\n\n" + end
    for a, op in (("(x %d && x %d)", "||"), ("(rawP.getD %d 0 &&& rawP.getD %d 0)", "|||")):
        o = osg.flat(OE, a, op); assert o in src, a; src = src.replace(o, osg.flat(E, a, op))
    src = src.replace(OL, lit).replace(TPL, sid)
    if M != 16:   # the engine's M = 16 constants (the M = 15 merged L_meta_56859 differs from 53126 exactly there)
        for o, n, c in (("(hL : L ≤ 16)", "(hL : L ≤ %d)" % M, 4), ("Nat.ble e.2 16", "Nat.ble e.2 %d" % M, 2), ("Nat.ble L 16", "Nat.ble L %d" % M, 1),
                        ("(e.2+1 ≤ 16)", "(e.2+1 ≤ %d)" % M, 1), ("decide (h+1 ≤ 16)", "decide (h+1 ≤ %d)" % M, 1), ("budget < 16", "budget < %d" % M, 1),
                        ("(floor : Imp [] 0 15)", "(floor : Imp [] 0 %d)" % (M - 1), 1), ("(tz 0) 15 1 S", "(tz 0) %d 1 S" % (M - 1), 2),
                        ("hlow : 15 ≤ k", "hlow : %d ≤ k" % (M - 1), 1), ("k = 15 :=", "k = %d :=" % (M - 1), 1), ("(tz 0) 15 t S", "(tz 0) %d t S" % (M - 1), 1)):
            assert src.count(o) == c, o; src = src.replace(o, n)
    if M != 16: assert src.count("⟨CC, 23⟩") == 1; src = src.replace("⟨CC, 23⟩", "⟨CC, %d⟩" % (7 + M))   # CC_f: output wire
    I = osg.instance(E, rows="all", drop1x=True); h = lambda x: "0x%x" % x
    def sub(pat, new):
        nonlocal src
        assert len(re.findall(pat, src, re.M)) == 1, pat
        src = re.sub(pat, lambda _: new, src, flags=re.M)
    sub(r"^def NN : Nat := \d+$", "def NN : Nat := %d" % I["NN"])
    for k in ("AA", "HX", "HY"): sub(r"^def %s : Nat := 0x[0-9a-f]+$" % k, "def %s : Nat := %s" % (k, h(I[k])))
    sub(r"^def TG : ℕ := 0x[0-9a-f]+$", "def TG : ℕ := %s" % h(I["TG"]))
    sub(r"^def rawP : List ℕ := \[.*\]$", "def rawP : List ℕ := [%s]" % ", ".join(h(w) for w in I["raw"]))
    sub(r"^def segsX : List \(ℕ × ℕ\) := .*$", "def segsX : List (ℕ × ℕ) := %s" % str(I["segX"]))
    sub(r"^def segsY : List \(ℕ × ℕ\) := .*$", "def segsY : List (ℕ × ℕ) := %s" % str(I["segY"]))
    sub(r"^def CC : List PEqualNP\.CircuitLowerBounds\.Gate := .*$",
        "def CC : List PEqualNP.CircuitLowerBounds.Gate := [%s]" % ", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates))
    return src

def bounds(E, secs=120):
    """rt = exact liveg size of G - Z for every Z of level <= 4 with an edge left (53126's bounds are these, 7/7 checked);
    on the box when PNP_BOX is set (8 at once). A Z whose liveg does not end in `secs` (single vertices: > 35 s) gets the
    best superset bound, which costs nothing (okEG1's Q.any shortcut); a level-4 Z without an answer is dropped."""
    from concurrent.futures import ThreadPoolExecutor
    allz = [z for k in (4, 3, 2, 1) for z in zs(E)[k]]
    import time; t0 = time.time(); took = {}
    def one(z):
        sub = [e for e in E if not (z >> e[0] & 1 or z >> e[1] & 1)]; t = time.time()
        o = osg.run([os.path.join(HERE, "liveg"), "8", ",".join("%d-%d" % e for e in sub), "0", "0", "0", "16", "26"], secs, "13")
        m = re.findall(r"N=(\d+) FOUND", o); took[z] = time.time() - t; return int(m[0]) if m else None
    with ThreadPoolExecutor(8 if os.environ.get("PNP_BOX") else 1) as ex: got = dict(zip(allz, ex.map(one, allz)))
    print("bounds: %.0f s wall, singles %s s, slowest other %.0f s" % (time.time() - t0, [round(took[z]) for z in zs(E)[1]],
          max([took[z] for z in allz if bin(z).count("1") > 1] or [0])), file=sys.stderr)
    rt = {}
    for z in allz:   # levels 4 -> 1, so supersets are known first
        if got[z] is not None: rt[z] = got[z]
        elif bin(z).count("1") < 4:
            sup = [rt[w] for w in rt if w & z == z and w != z]
            if sup: rt[z] = max(sup)
    print("bounds: %d Zs, %d by liveg, %d from supersets" % (len(rt), sum(v is not None for v in got.values()), len(rt) - sum(v is not None for v in got.values())), file=sys.stderr)
    return rt

def lemma_at(lines, n):   # name of the lemma holding 1-based line n
    for l in reversed(lines[:n]):
        m = re.match(r"(?:lemma|theorem) (\w+)", l)
        if m: return m.group(1)

def isolate(src, keep):   # every kernel check of the tail outside `keep` (a regex on lemma names) becomes sorry
    fl = src.split("\n"); t0 = next(i for i, l in enumerate(fl) if l.startswith("def P5 ")); cur = None
    for i in range(t0, len(fl)):
        m = re.match(r"(?:lemma|theorem) (\w+)", fl[i]); cur = m.group(1) if m else cur
        if "decide +kernel" in fl[i] and cur and not re.match(keep, cur): fl[i] = fl[i].replace("by decide +kernel", "by sorry")
    return "\n".join(fl)

def box_compile(files, mem="16G", par=7, tmo="25m"):
    """{path: (rc, peak_kb, error lines)} through rcompile.sh (the box); None when the box is down"""
    r = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", mem, "-p", str(par), "-t", tmo] + files, capture_output=True, text=True)
    if r.returncode == 76: return None
    out = {}
    for f in files:
        log = open(f + ".rlog").read() if os.path.exists(f + ".rlog") else ""
        m = re.search(r"^%s rc=(\d+) peak_kb=(\d*)" % re.escape(os.path.basename(f)), r.stdout, re.M)
        out[f] = (int(m.group(1)) if m else -1, int(m.group(2) or 0) if m else 0, [int(x) for x in re.findall(r"^\S+?:(\d+):\d+: error", log, re.M)])
    return out

FLOOR_W = (8, None)   # baseFloor cube: t = 0 block width, {t: width} for other t cut too; env FLOOR_W="4;1:4,2:8"
if os.environ.get("FLOOR_W"):
    _w, _t = (os.environ["FLOOR_W"].split(";") + [""])[:2]
    FLOOR_W = (int(_w), {int(x.split(":")[0]): int(x.split(":")[1]) for x in _t.split(",") if x})
HEAVY_KB = 7_500_000   # a check over this alone is cut into cubes (52298: Z=16 14.3 GB uncubed, 6.0 GB cubed)

SNAME = r"(p_|g_|p0P|gP|pT|strong)(%s)(_\d+|Cover|All)?$"

def fit(outp, mk, E, rt, gw, cube, blocks, rounds=int(os.environ.get("FIT_ROUNDS", "8"))):
    """box loop, every piece in its own file (all other kernel checks sorry), all of a round at once:
      single vertex z (when its bound beats its supersets): tried as is, in cubes and one less; the first that passes stays;
      levels 2-4 (+ the root cover): an error lowers that Z;  baseFloor: too heavy or slow -> NlkIas9's cube form;
      root case: too heavy or slow -> cut in two halves (keys), an error stops the fit.
    Settled pieces are not tried again. Ends with the full file compiled on the box."""
    from concurrent.futures import ThreadPoolExecutor
    d = outp + ".fit"; os.makedirs(d, exist_ok=True)
    best = lambda z: max([rt[w] for w in rt if w & z == z and w != z] or [-1])
    done_s, done_r, floor_ok, lev_ok = set(), set(), False, False
    blocks = list(blocks); stp = os.path.join(d, "state.json")
    if os.path.exists(stp):   # resume after a stop (box resize, crash): settled pieces stay settled
        st = json.load(open(stp)); rt.clear(); rt.update({int(z): l for z, l in st["rt"].items()}); cube.clear(); cube.update(st["cube"])
        blocks = [tuple(b) for b in st["blocks"]]; done_s = set(st["done_s"]); done_r = {tuple(b) for b in st["done_r"]}
        floor_ok, lev_ok = st["floor_ok"], st["lev_ok"]; print("fit: resumed from %s" % stp, file=sys.stderr)
    PAR = int(os.environ.get("FIT_PAR", "6"))   # per box job (two jobs at once): 2 x 6 x 9G inside the 128 GB box
    for k in range(rounds):
        hard = [z for z in zs(E)[1] if z in rt and rt[z] > best(z) and z not in done_s]
        allh = "|".join(str(z) for z in zs(E)[1] if z in rt) or "x"
        src = mk(rt, gw, cube, blocks); files = {}
        def put(name, kind, key, text):
            f = os.path.join(d, name); open(f, "w").write(text); files[f] = (kind, key)
        for z in hard:
            for tag, L, c in (("a", rt[z], False), ("c", rt[z], True), ("d", rt[z] - 1, False)):
                if L <= best(z): continue
                r2 = dict(rt); r2[z] = L; c2 = (set(cube) - {z}) | ({z} if c else set())
                put("s%d%s.lean" % (z, tag), "single", (z, L, c), isolate(mk(r2, gw, c2, blocks), SNAME % z))
        if not lev_ok: put("lev.lean", "lev", None, isolate(src, r"(?!%s)([pg]_\d+|casesCover)$" % (SNAME % allh)))
        if not floor_ok: put("floor.lean", "floor", None, isolate(src, r"(baseFloor|base0_\d+|base0Cover|baseT_\d+)$"))
        for i, b in enumerate(blocks):
            if b not in done_r: put("r%d.lean" % i, "root", b, isolate(src, r"case_%d$" % i))
        sf = [f for f, v in files.items() if v[0] == "single"]; of = [f for f in files if f not in sf]
        print("fit %d: %d single tries, %d other files, %d root cases" % (k, len(sf), len(of), len(blocks)), file=sys.stderr, flush=True)
        with ThreadPoolExecutor(2) as ex:   # two box jobs 30 s apart (both git checkout there); FIT_PAR files of 9G each
            j1 = ex.submit(box_compile, sf, "9G", PAR, "8m") if sf else None
            j2 = ex.submit(lambda: (__import__("time").sleep(30 if sf else 0), box_compile(of, "9G", PAR, "10m"))[1]) if of else None
            r1 = j1.result() if j1 else {}; r2 = j2.result() if j2 else {}
        if r1 is None or r2 is None: print("box unreachable", file=sys.stderr); return None
        res = {**r1, **r2}; ok = {}; split = []
        for f, (kind, key) in files.items():
            rc, kb, errs = res[f]; good = rc == 0 and not errs and kb <= HEAVY_KB
            print("fit %d %s rc=%d %.1f GB errors=%d" % (k, os.path.basename(f), rc, kb / 1e6, len(errs)), file=sys.stderr, flush=True)
            if kind == "single": ok[key] = good
            elif kind == "lev":
                lines = open(f).read().split("\n")
                bad = {int(m.group(2)) for n in errs for m in [re.match(r"(p|g)_(\d+)$", lemma_at(lines, n) or "")] if m}
                if errs and not bad: print("lev: errors outside p_Z / g_Z: %s" % [lemma_at(lines, n) for n in errs[:5]], file=sys.stderr); return None
                for z in bad: rt[z] -= 1
                if rc != 0 and not errs: print("lev killed (rc=%d)" % rc, file=sys.stderr); return None
                lev_ok = not bad
            elif kind == "floor":
                if errs: print("baseFloor fails: errors (bounds too weak for the root)", file=sys.stderr); return None
                if good: floor_ok = True
                elif 0 not in cube: cube.add(0)
                else: print("baseFloor too heavy even as cubes (rc=%d, %.1f GB)" % (rc, kb / 1e6), file=sys.stderr); return None
            else:
                if errs: print("root case %x fails: errors" % key[0], file=sys.stderr); return None
                if good: done_r.add(key)
                else:
                    bits = [b for b in range(key[0].bit_length()) if key[0] >> b & 1]
                    if len(bits) == 1: print("root case key %d too heavy alone (rc=%d, %.1f GB)" % (bits[0], rc, kb / 1e6), file=sys.stderr); return None
                    h = len(bits) // 2; split.append((key, [(sum(1 << b for b in bits[:h]), 0), (sum(1 << b for b in bits[h:]), key[1])]))
        for old, new in split:
            i = blocks.index(old); blocks[i:i + 1] = new
        for z in hard:
            pick = next(((L, c) for (y, L, c), v in ok.items() if y == z and v), None)   # dict order = a, c, d
            if pick is None and rt[z] - 1 <= best(z): pick = (rt[z] - 1, False)
            if pick is None: rt[z] -= 1; cube.discard(z)
            else:
                rt[z] = pick[0]; cube.discard(z); cube |= {z} if pick[1] else set(); done_s.add(z)
        json.dump(dict(rt=rt, cube=sorted(cube), blocks=blocks, done_s=sorted(done_s), done_r=sorted(done_r), floor_ok=floor_ok, lev_ok=lev_ok), open(stp, "w"))
        left = [z for z in zs(E)[1] if z in rt and rt[z] > best(z) and z not in done_s]
        if not left and lev_ok and floor_ok and all(b in done_r for b in blocks): break
    else:
        print("fit did not settle in %d rounds" % rounds, file=sys.stderr); return None
    full = os.path.join(d, "full.lean"); src = mk(rt, gw, cube, blocks); open(full, "w").write(src)
    if len(src.encode()) > 512 * 1024: print("over 512 KiB: %d bytes" % len(src.encode()), file=sys.stderr); return None
    rc, kb, errs = box_compile([full], "16G", 1, os.environ.get("FIT_FULL_T", "25m"))[full]   # autosolve: FIT_FULL_T=15m (checker: 20 min)
    log = open(full + ".rlog").read(); t = re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)", log)
    print("full: rc=%d %.1f GB %s errors=%d cube=%s root cases=%d" % (rc, kb / 1e6, t.group(1) if t else "?", len(errs), sorted(cube), len(blocks)), file=sys.stderr)
    return (rt, gw, cube, blocks) if rc == 0 and not errs else None

def main():
    a = sys.argv[1:]; inp, outp = a[0], a[1]
    clone = os.path.join(HERE, "..", "..", "pequalnp-proofs")
    tpl = open(a[a.index("--tpl") + 1]).read() if "--tpl" in a else subprocess.run(
        ["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % TPL], capture_output=True, text=True, check=True).stdout
    if inp.endswith(".lean"):   # a merged file: its graph, witness, id (tests)
        s = open(inp).read(); sid = re.search(r"^namespace PEqualNP\.Outside\.(\w+)$", s, re.M).group(1)
        gates = [(o, int(x), int(y)) for o, x, y in re.findall(r"⟨\.(and|or|not), \[(\d+), (\d+)\]⟩", re.search(r"^def CC .*$", s, re.M).group(0))]
    else:
        g = json.load(open(inp))["gap"]; s = g["statement"]; sid = g["id"].replace("-", "_")
        gates = [tuple(x) for x in json.loads(a[a.index("--gates") + 1])] if "--gates" in a else None
    lit, E = graph(s)
    if gates is None:
        w = osg.lsg_witness(E, M, 60)
        if not w: print("no %d-gate AND/OR witness from lsg" % M, file=sys.stderr); sys.exit(2)
        gates = w
    if "--rt-from" in a:
        r = open(a[a.index("--rt-from") + 1]).read()
        rt = {int(z): int(l) for z, l in re.findall(r"^lemma p_(\d+) : Imp \[\] \d+ (\d+) :=", r, re.M)}
        gw = {int(z) for z in re.findall(r"^lemma g_(\d+) : HasGrade 1 \(\d+,\d+\) := gradeWeak", r, re.M)}
    elif "--rt" in a:
        rt = json.loads(a[a.index("--rt") + 1]); rt = {int(k): v for k, v in rt.items()}; gw = set()
    elif os.path.exists(outp + ".rt.json"):   # bounds of an earlier run (liveg on 162 Zs takes ~10 min on the box)
        rt, gw = {int(k): v for k, v in json.load(open(outp + ".rt.json")).items()}, set()
    else:
        rt, gw = bounds(E), set(); json.dump(rt, open(outp + ".rt.json", "w"))
    cube = {int(x) for x in a[a.index("--cube") + 1].split(",")} if "--cube" in a else set()
    blocks = blocks6()
    if "--fit" in a:
        r = fit(outp, lambda rt, gw, cube, blocks: render(tpl, E, lit, sid, gates, rt, gw, blocks, cube), E, rt, gw, cube, blocks)
        if r is None: sys.exit(2)
        rt, gw, cube, blocks = r
    src = render(tpl, E, lit, sid, gates, rt, gw, blocks, cube)
    open(outp, "w", encoding="utf-8").write(src)
    print("wrote %s: %d bytes, %d restrictions" % (outp, len(src.encode()), len(rt)))

if __name__ == "__main__":
    main()
