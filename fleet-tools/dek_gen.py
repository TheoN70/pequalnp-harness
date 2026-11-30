#!/usr/bin/env python3
"""dek_gen.py: Table 2 M >= 14 on Dekelsb's engine, regenerated section by section from the table (Harness4, 2026-11-29).
Sections done so far (each replaces the matching block of a Dekelsb file, so it can be tested on a merged one):
  floor: iroot : Imp [] 0 13 by imp_run over one piece (t, all keys, phase 1) per t < 13, each its own decide
         (48533: every whole piece is false in dek_engine within 8 s; Dekelsb's split by keys is a time choice).
  grades: the grade 2 / 3 raise lists (up<t>s<s>d<d>, solver output in Dekelsb's files): grade t starts from cut3 shifted
         by t - 1, then t - 1 rounds, each over |Z| = 3, 2, 1: every entry (Z, b) whose grade t - 1 value is >= b + 1 and whose
         gradeUpTest (BinarySearch.chk [] (pr cur Z) Z (b + t) t FF 1 = false, in dek_engine) passes is raised by one.
         48533: 8 of 9 groups equal Dekelsb's, the last raises 5 more (all 5 checked by the kernel on the box, 9.6 GB).
  instance: the unit's data in a plain Dekelsb template (a Table 2 M = 14 file without its bs* cuts, e.g. 48533's): id, table,
         NN / AA / HX / HY / TG / rawP / segs (sol_gen.instance: 48533's bit for bit), f / EF (minimal true points), a 14-gate
         AND/OR witness (lst, seeds raced on SLOTS cores), csig / cwire dropped (used only by Dekelsb's cuts); MM kept.
  floor auto: a piece per t, split into 4 key blocks for t = 0 and when its okS chk costs more than FLOOR_S (3) s in dek_engine (48533, 47447: t = 1).
  faces: every restriction candidate (sol13_gen.zs: 12-bit Z, |Z| <= 3, not constant, not one input) with bound
         live(restr) - |Z| - 1 >= DEK_FACE_MIN (4): exactly Dekelsb's kept faces in 48533 (56 of 212) and 48111; parts of 8 per level (face1 = |Z| = 3, face2 = 2, face3 = 1), okE-checked;
         kz rebuilt over them (slot (Z % 64 + a (Z / 64)) % mod, smallest collision-free mod, then a; value = OR of the cut masks
         of Z's bits; groups of 15) and the grade 1-3 face tests sg<t>face* regenerated. Run grades, covers, floor after it.
  covers: the grade 2 / 3 root checks gm<t> as key blocks (key_blocks): the fewest of 1, 2, 4, 8 blocks with every block's
         chk <= COVER_S (2.5) s in dek_engine (48533: grade 2 whole 6.5 s -> 4 blocks <= 2.0 s; grade 3 whole 0.0 s -> 1).
         Grade 1 (48533: 78.6 s over 39 keys + phase 1): phase 1 alone, keys packed by cost up to DEK_PACK_S (7) s, a key above
         DEK_KEY_CUT_S (8) s alone and cut by dek_cuts (two-level memo cuts; key 19: 13.8 s).
usage: python3 -I dek_gen.py regen <template.lean> <lease.json> <out.lean>   (instance -> faces -> floor auto -> grades -> covers)
       python3 -I dek_gen.py floor <in.lean> <out.lean> [t:blocks,...|auto]
       python3 -I dek_gen.py faces <in.lean> <out.lean>
       python3 -I dek_gen.py covers <in.lean> <out.lean>   (after grades: reads the file's own raise lists through raise_lists)
       python3 -I dek_gen.py grades <in.lean> <out.lean>   (in.lean: a Dekelsb file, its faces / cut3 in place)   (48533: 0:4,1:4 -> whole file 10:28 / 9.98 GB on the box,
       the same as with Dekelsb's floor; the file's elaboration alone, every decide sorry, is 9.6 GB)
"""
import os, re, sys, time
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
OPT = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

def key_blocks(MM, nb):   # nb blocks of the MM keys; the last carries phase 1 (mFull needs one phase-1 entry)
    ks = list(range(MM)); w = -(-MM // nb)
    bl = [(sum(1 << k for k in ks[i:i + w]), 0) for i in range(0, MM, w)]
    bl[-1] = (bl[-1][0], 1); return bl

def floor_block(MM, L=13, K=12, split=None):
    """one piece list per t; split = {t: number of key blocks} for the heavy t (each block its own decide)"""
    full = (1 << MM) - 1; split = split or {}
    o = []; names = []
    for t in range(L):
        pieces = [(full, 1)] if t not in split else key_blocks(MM, split[t])
        for j, (H, ph) in enumerate(pieces):
            nm = "floorPiece%d" % t if len(pieces) == 1 else "floorPiece%db%d" % (t, j); names.append(nm)
            o.append("def %s : List (ℕ × ℕ × ℕ) := [(%d,0x%x,%d)]" % (nm, t, H, ph))
            o.append(OPT + "lemma %sOk : %s.all (okS cut3 0 %d) = true := by decide +kernel" % (nm, nm, K))
    o.append("def floorPieces := " + " ++ (".join(names) + ")" * (len(names) - 1))
    oks = "%sOk" % names[-1]
    for nm in reversed(names[:-1]): oks = "appS %sOk (%s)" % (nm, oks)
    o.append(OPT + "lemma iroot : Imp [] 0 %d := imp_run floorPieces bounds3 (by decide +kernel) (%s)" % (L, oks))
    return "\n".join(o)

FLOOR_S = float(os.environ.get("DEK_FLOOR_S", "3"))
def floor_split(D, L=13, K=12, log=None):
    import dek_engine as de
    R = de.Root(D, D["MM"]); Q = [e for e in D["cut3"] if e[0] != 0]; FF = (1 << D["MM"]) - 1
    sp = {0: 4}   # t = 0 always split: 1.2 s in dek_engine but the heaviest whole piece in Lean (48533: 10.7 GB alone)
    for t in range(L):
        t0 = time.time(); r = R.chk(Q, 0, K, t, FF, 1, glob=True); dt = time.time() - t0
        assert r is False, "floor piece t = %d not false in dek_engine" % t
        if log: log("floor t=%d %.1fs" % (t, dt))
        if dt > FLOOR_S: sp[t] = 4
    return sp

def witness14(T, M=14, seeds=8, secs=120):
    """a monotone M-gate circuit (lst mode 0, seeds raced): [(op, a, b)] on wires 0..5 then 6.."""
    import subprocess
    here = os.path.dirname(os.path.realpath(__file__))
    for rnd in range(3):
        ps = [subprocess.Popen([os.path.join(here, "lst"), "0", str(M), str(rnd * seeds + s + 1), str(secs), "6", "0", str(T)],
                               stdout=subprocess.PIPE, text=True) for s in range(seeds)]
        outs = [q.communicate()[0] for q in ps]
        for o in outs:
            if o.startswith("FOUND"):
                return [(op.lower(), int(a), int(b)) for op, a, b in re.findall(r"^w\d+ = (AND|OR)\(w(\d+),w(\d+)\)$", o, re.M)]
    return None

def replace_instance(src, gap, gates):
    import sol_gen as sg
    sid = gap["id"].replace("-", "_")
    tstr = re.search(r"Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)", gap["statement"]).group(1)
    T = int(tstr.split("*")[0]) * 2 ** 32 + int(tstr.split("+")[1]); I = sg.instance(T)
    old = re.search(r"theorem PEqualNP\.Outside\.(L_meta_\d+) :", src).group(1)
    otstr = re.search(r"Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)", src).group(1)
    src = src.replace(old, sid).replace(otstr, tstr)
    def sub(pat, new):
        nonlocal src
        assert len(re.findall(pat, src, re.M)) == 1, pat
        src = re.sub(pat, lambda _: new, src, flags=re.M)
    for n in ("NN", "AA", "HX", "HY", "TG"): sub(r"^def %s : (Nat|ℕ) := 0x[0-9a-f]+$" % n, "def %s : %s := 0x%x" % (n, "Nat" if n != "TG" else "ℕ", I[n]))
    sub(r"^def rawP : List ℕ := \[.*\]$", "def rawP : List ℕ := [%s]" % ", ".join("0x%x" % x for x in I["raw"]))
    for n, k in (("segsX", "segX"), ("segsY", "segY")): sub(r"^def %s : List \(ℕ × ℕ\) := .*$" % n, "def %s : List (ℕ × ℕ) := [%s]" % (n, ", ".join("(%d,%d)" % e for e in I[k])))
    sub(r"^def f \(x : Fin 6 → Bool\) : Bool := .*$", "def f (x : Fin 6 → Bool) : Bool := " + " || ".join(sg.mono(m, lambda i: "x %d" % i) for m in I["mins"]))
    sub(r"^def EF : ℕ := .*$", "def EF : ℕ := " + " ||| ".join(sg.mono(m, lambda i: "rawP.getD %d 0" % i).replace("&&", "&&&") for m in I["mins"]))
    sub(r"^  ⟨\[⟨\.(or|and), .*\], \d+⟩$", "  ⟨[%s], %d⟩" % (", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates), 6 + len(gates) - 1))
    src = re.sub(r"^def (csig\d+ : ℕ|cwire\d+ : W) := .*\n", "", src, flags=re.M)
    if "set_option Elab.async false" not in src:   # one declaration at a time: async elaboration let heavy kernel checks overlap
        src = src.replace("import PEqualNP.Defs\n", "import PEqualNP.Defs\nset_option Elab.async false\n", 1)   # (47447: OOM at 12G with it on)
    return src

def replace_floor(src, split=None):
    MM = int(re.search(r"^def MM : ℕ := (\d+)$", src, re.M).group(1))
    a = src.index("def floorPiece0 ")
    b = src.index("\n", src.index("lemma iroot : Imp [] 0 13 :="))
    a = src.rfind("\n", 0, a) + 1
    while src[src.rfind("\n", 0, a - 1) + 1:a].startswith("set_option"): a = src.rfind("\n", 0, a - 1) + 1
    return src[:a] + floor_block(MM, split=split) + src[b:]

PC = lambda z: bin(z).count("1")
COST = {}   # (t, Z, b) -> dek_engine seconds of its gradeUpTest: one kernel check holds its entries' terms together, so chunks are cut by
            # cost (48533 grade 3: (128,8), (256,8) at 2.3 s each in one 12-entry chunk took the file from 10.0 to 17.0 GB)
CHUNK_S = float(os.environ.get("DEK_CHUNK_S", "0.5"))
UP_SKIP_S = float(os.environ.get("DEK_UP_SKIP_S", "0.25"))   # Dekelsb leaves out the raises that cost >= 0.3 s (48533: exactly his 5;
                                                             # 47447: (32,8) 5.6 s alone took the file to 14.2 GB RSS)

def chunks(t, g, chunk=12):
    out, cur, c = [], [], 0.0
    for e in g:
        x = COST.get((t,) + tuple(e), 0.0)
        if cur and (len(cur) >= chunk or c + x > CHUNK_S): out.append(cur); cur, c = [], 0.0
        cur.append(e); c += x
    return out + [cur] if cur else out
def prz(T, Z): return [e for e in T if (Z & e[0]) == Z and Z != e[0]]

def raise_lists(D, tmax=3, log=None):
    """{(t, s, d): [(Z, b), ...]} the entries raised by one in round s over |Z| = d (order of the current table)"""
    import dek_engine as de
    R = de.Root(D, D["MM"]); FF = (1 << D["MM"]) - 1; cut3 = D["cut3"]; prev = list(cut3); out = {}; COST.clear()
    for t in range(2, tmax + 1):
        cur = [(z, max(0, h + 1 - t)) for z, h in cut3]
        for s in range(1, t):
            for d in (3, 2, 1):
                grp = []
                for z, b in cur:
                    if PC(z) != d or not any(x[0] == z and x[1] >= b + 1 for x in prev) or b + t + 1 > 15: continue
                    t0 = time.time(); r = R.chk(prz(cur, z), z, b + t, t, FF, 1); COST[(t, z, b)] = time.time() - t0
                    if log: log("t%d s%d d%d z=%d b=%d chk=%s %.1fs" % (t, s, d, z, b, r, time.time() - t0))
                    if r is False and COST[(t, z, b)] <= UP_SKIP_S: grp.append((z, b))   # a costly raise is left out (sound: weaker table)
                out[(t, s, d)] = grp; zs = {z for z, _ in grp}
                cur = [(z, b + 1) for z, b in grp] + [x for x in cur if x[0] not in zs]
        prev = cur
    return out

def grade_block(t, ups, chunk=12):
    """Lean for grade t's raise rounds, from baseTab<t> / baseGrd<t> to tab<t>s<t-1>d1 / grd<t>s<t-1>d1"""
    PT, PG = ("baseTab1", "baseGrd1") if t == 2 else ("tab%ds%dd1" % (t - 1, t - 2), "grd%ds%dd1" % (t - 1, t - 2))
    P, G = "baseTab%d" % t, "baseGrd%d" % t; o = []
    for s in range(1, t):
        for d in (3, 2, 1):
            g = ups[(t, s, d)]; n = "up%ds%dd%d" % (t, s, d); tb, gd = "tab%ds%dd%d" % (t, s, d), "grd%ds%dd%d" % (t, s, d)
            if not g:
                o.append("def %s : List (ℕ × ℕ) := %s" % (tb, P)); o.append("lemma %s : ∀ e ∈ %s, HasGrade %d e := %s" % (gd, tb, t, G))
                P, G = tb, gd; continue
            parts = chunks(t, g, chunk)
            for j, part in enumerate(parts):
                q = "%sp%d" % (n, j)
                o.append("def %s : List (ℕ × ℕ) := [%s]" % (q, ", ".join("(%d,%d)" % e for e in part)))
                o.append(OPT + "lemma %sInBase : %s.all (fun e => %s.any (fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2)) = true := by decide +kernel" % (q, q, P))
                o.append(OPT + "lemma %sInPrev : %s.all (fun e => %s.any (fun x => Nat.beq x.1 e.1 && Nat.ble (e.2 + 1) x.2)) = true := by decide +kernel" % (q, q, PT))
                o.append(OPT + "lemma %sTest : %s.all (gradeUpTest %d %s) = true := by decide +kernel" % (q, q, t, P))
                o.append("lemma %sGrade : ∀ e ∈ %s.map (fun x => (x.1, x.2 + 1)), HasGrade %d e :=\n  addGradeUp (by decide) (subGrades %s %sInBase) (subGradesUp %s %sInPrev) %s %sTest"
                         % (q, q, t, G, q, PG, q, G, q))
            qs = ["%sp%d" % (n, j) for j in range(len(parts))]
            allx = qs[-1] and "(%s.map (fun x => (x.1, x.2 + 1)))" % qs[-1]; gr = "%sGrade" % qs[-1]
            for q in reversed(qs[:-1]):
                allx = "(%s.map (fun x => (x.1, x.2 + 1))) ++ (%s)" % (q, allx); gr = "joinGradesRaw %sGrade (%s)" % (q, gr)
            o.append("def %sAll : List (ℕ × ℕ) := %s" % (n, allx))
            o.append("lemma %sAllGrade : ∀ e ∈ %sAll, HasGrade %d e := %s" % (n, n, t, gr))
            o.append("def %s : List (ℕ × ℕ) := %sAll ++ %s.filter (fun x => !%sAll.any (fun y => Nat.beq x.1 y.1))" % (tb, n, P, n))
            o.append("lemma %s : ∀ e ∈ %s, HasGrade %d e :=\n  joinGradesRaw %sAllGrade (fun e he => %s e (List.mem_of_mem_filter he))" % (gd, tb, t, n, G))
            P, G = tb, gd
    return "\n".join(o)

def grade_table(D, ups, t):   # table<t> = pr tab<t>s<t-1>d1 0, as the Lean builds it
    cur = [(z, max(0, h + 1 - t)) for z, h in D["cut3"]]
    for s in range(1, t):
        for d in (3, 2, 1):
            g = ups.get((t, s, d), []); zs = {z for z, _ in g}
            cur = [(z, b + 1) for z, b in g] + [x for x in cur if x[0] not in zs]
    return [e for e in cur if e[0] != 0]

COVER_S = float(os.environ.get("DEK_COVER_S", "2.5"))
def pick_blocks(D, T, t, K=13, log=None):
    import dek_engine as de
    R = de.Root(D, D["MM"])
    for nb in (1, 2, 4, 8):
        bl = key_blocks(D["MM"], nb); ok = True
        for H, ph in bl:
            t0 = time.time(); r = R.chk(T, 0, K, t, H, ph); dt = time.time() - t0
            if log: log("grade %d blocks %d: 0x%x,%d -> %s %.1fs" % (t, nb, H, ph, r, dt))
            assert r is False, "grade %d block not false in dek_engine" % t
            if dt > COVER_S: ok = False; break
        if ok: return bl
    return bl

PACK_S = float(os.environ.get("DEK_PACK_S", "7"))     # grade 1: keys packed greedily by dek_engine cost up to this per block
KEY_CUT_S = float(os.environ.get("DEK_KEY_CUT_S", "8"))   # a key costing more alone goes through dek_cuts (48533: key 19, 9.6-13.8 s; next key <= 6.5 s)
def pack_keys(D, T, t, K=13, log=None):
    """[(H, ph)]: phase 1 alone (H = 0), keys packed by cost; returns (blocks, heavy keys)"""
    import dek_engine as de
    R = de.Root(D, D["MM"]); cost = {}
    for k in range(D["MM"]):
        t0 = time.time(); r = R.chk(T, 0, K, t, 1 << k, 0); cost[k] = time.time() - t0
        assert r is False, "key %d not false" % k
    if log: log("grade %d key costs %s" % (t, sorted(((round(c, 1), k) for k, c in cost.items()), reverse=True)[:8]))
    heavy = [k for k, c in cost.items() if c > KEY_CUT_S]; bl, cur, c = [], 0, 0.0
    for k in sorted(cost, key=lambda k: -cost[k]):
        if k in heavy: bl.append((1 << k, 0)); continue
        if cur and c + cost[k] > PACK_S: bl.append((cur, 0)); cur, c = 0, 0.0
        cur |= 1 << k; c += cost[k]
    if cur: bl.append((cur, 0))
    return bl + [(0, 1)], heavy

def cover_block(t, bl, K=13):
    o = []
    for i, (H, ph) in enumerate(bl):
        o.append(OPT + "lemma gcheck%dp%d : BinarySearch.chk [] table%d 0 %d %d 0x%x %d = false := by decide +kernel" % (t, i, t, K, t, H, ph))
    o.append("def gm%d : List (ℕ × ℕ) := [%s]" % (t, ", ".join("(0x%x,%d)" % b for b in bl)))
    o.append(OPT + "lemma gm%dcovers : mFull gm%d = true := by decide +kernel" % (t, t))
    o.append("lemma checked%d : ∀ p ∈ gm%d, BinarySearch.chk [] table%d 0 %d %d p.1 p.2 = false := by\n  intro p hp\n"
             "  simp only [gm%d, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n" % (t, t, t, K, t, t)
             + ("  subst hp; exact gcheck%dp0" % t if len(bl) == 1 else
                "  rcases hp with %s\n%s" % (" | ".join(["h"] * len(bl)), "\n".join("  · subst h; exact gcheck%dp%d" % (t, i) for i in range(len(bl))))))
    return "\n".join(o)

def replace_covers(src, blocks):
    for t, bl in blocks.items():
        a = src.index("lemma gcheck%dp0 " % t); a = src.rfind("\n", 0, a) + 1
        while src[src.rfind("\n", 0, a - 1) + 1:a].startswith("set_option"): a = src.rfind("\n", 0, a - 1) + 1
        b = src.index("lemma invalid%d " % t)
        src = src[:a] + cover_block(t, bl) + "\n" + src[b:]
    return src

def nest(op, names):   # Dekelsb's right-nested joins: op a (op b (c))
    return names[0] if len(names) == 1 else "%s %s (%s)" % (op, names[0], nest(op, names[1:]))

FACE_MIN = int(os.environ.get("DEK_FACE_MIN", "4"))   # Dekelsb's kept faces = exactly the bounds >= 4 (48533, 48111): all 212 faces
                                                      # cost 66 s for grade 1 and 547 KB (> 512 KiB)
def face_lists(T):
    import sol13_gen as s13
    rows = {}; proj = {sum(1 << a for a in range(64) if a >> i & 1) for i in range(6)}
    for z in s13.zs(T):
        if s13.restr(T, z) in proj: continue   # a single input: no bound (live does not stop on it)
        o = __import__("subprocess").run([os.path.join(os.path.dirname(os.path.realpath(__file__)), "live"), "%016x" % s13.restr(T, z), "0x3f", "0", "0", "0", "13", "26"],
                                         capture_output=True, text=True, timeout=600).stdout
        mm = re.search(r"N=(\d+) FOUND", o)
        if mm and int(mm.group(1)) - PC(z) - 1 >= FACE_MIN: rows[z] = int(mm.group(1)) - PC(z) - 1
    return {lev: sorted((z, b) for z, b in rows.items() if PC(z) == 4 - lev) for lev in (1, 2, 3)}

def faces_block(F, part=8):
    o = []; prev = "bounds0"
    for lev in (1, 2, 3):
        ps = [F[lev][i:i + part] for i in range(0, len(F[lev]), part)]; ns = ["face%dpart%d" % (lev, j) for j in range(len(ps))]
        for n, pl in zip(ns, ps):
            o.append("def %s : List (ℕ × ℕ) := [%s]" % (n, ", ".join("(%d,%d)" % e for e in pl)))
            o.append(OPT + "lemma %sTest : %s.all (fun e => okE [] (pr cut%d e.1) e) = true := by decide +kernel" % (n, n, lev - 1))
            o.append("lemma %sBound : ∀ e ∈ %s, Imp [] e.1 e.2 := okAll %sTest %s" % (n, n, n, prev))
        cat = lambda xs: xs[0] if len(xs) == 1 else "%s ++ (%s)" % (xs[0], cat(xs[1:]))
        o.append("def cut%d := (%s) ++ cut%d" % (lev, cat(ns), lev - 1))
        o.append("lemma bounds%d : ∀ e ∈ cut%d, Imp [] e.1 e.2 := apI (%s) %s" % (lev, lev, nest("apI", [n + "Bound" for n in ns]), prev))
        prev = "bounds%d" % lev
    return "\n".join(o), {lev: ["face%dpart%d" % (lev, j) for j in range(-(-len(F[lev]) // part))] for lev in (1, 2, 3)}

def sg_block(t, names):
    o = ["lemma sg%dcut0 : ∀ e ∈ cut0, HasGrade %d (gradedRow %d e) := by simp [cut0]" % (t, t, t)]
    for lev in (1, 2, 3):
        for n in names[lev]:
            o.append(OPT + "lemma sg%d%sTest : %s.all (gradeTest %d cut%d) = true := by decide +kernel" % (t, n, n, t, lev - 1))
            o.append("lemma sg%d%s : ∀ e ∈ %s, HasGrade %d (gradedRow %d e) := addGrades %sBound sg%dcut%d sg%d%sTest" % (t, n, n, t, t, n, t, lev - 1, t, n))
        o.append("lemma sg%dcut%d : ∀ e ∈ cut%d, HasGrade %d (gradedRow %d e) := joinGrades (%s) sg%dcut%d"
                 % (t, lev, lev, t, t, nest("joinGrades", ["sg%d%s" % (t, n) for n in names[lev]]), t, lev - 1))
    return "\n".join(o)

def kz_block(T, Zs):
    import sol13_gen as s13, sol_gen as sg
    cm = s13.cut_masks(sg.instance(T)); val = {z: 0 for z in [0] + list(Zs)}
    for z in val: val[z] = 0 if z == 0 else __import__("functools").reduce(lambda a, i: a | cm[i], [i for i in range(12) if z >> i & 1], 0)
    for md in range(len(val), 4096):
        for a in range(md):
            sl = {}
            if all(sl.setdefault((z % 64 + a * (z // 64)) % md, z) == z for z in val):
                flat = [val[sl[h]] if h in sl else 0 for h in range(md)]
                gs = [flat[i:i + 15] for i in range(0, md, 15)]
                o = ["def kmGroup%d : Array Nat := #[%s]" % (k, ", ".join("0x%x" % v for v in g)) for k, g in enumerate(gs)]
                o.append("def kmAll : Array (Array Nat) := #[%s]" % ", ".join("kmGroup%d" % k for k in range(len(gs))))
                o.append("def kz (Z : Nat) : Nat := let h := (Z %% 64 + %d*(Z / 64)) %% %d; (kmAll[h/15]?.getD #[])[h%%15]?.getD 0" % (a, md))
                return "\n".join(o), (a, md)

def replace_faces(src, F):
    T = int(re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", src).group(1)) * 2 ** 32 + int(re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", src).group(2))
    kb, am = kz_block(T, [z for lev in F for z, _ in F[lev]])
    a = src.index("def kmGroup0 "); b = src.index("\n", src.index("def kz (Z : Nat)")) + 1
    src = src[:a] + kb + "\n" + src[b:]
    fb, names = faces_block(F)
    a = src.index("def face1part0 "); b = src.index("\n", src.index("lemma bounds3 :")) + 1
    a = src.rfind("\n", 0, a) + 1
    src = src[:a] + fb + "\n" + src[b:]
    for t in (1, 2, 3):
        a = src.index("lemma sg%dcut0 " % t); b = src.index("def baseTab%d " % t)
        src = src[:a] + sg_block(t, names) + "\n" + src[b:]
    return src, am

def replace_grades(src, ups, tmax=3):
    for t in range(2, tmax + 1):
        a = src.index("def up%ds1d3p0 " % t); a = src.rfind("\n", 0, a) + 1
        while src[src.rfind("\n", 0, a - 1) + 1:a].startswith("set_option"): a = src.rfind("\n", 0, a - 1) + 1
        b = src.index("def table%d := pr tab%ds%dd1 0" % (t, t, t - 1))
        src = src[:a] + grade_block(t, ups) + "\n" + src[b:]
    return src

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "regen":   # template lease out
        import json, dek_engine as de
        tpl, leasep, outp = sys.argv[2:5]; gap = json.load(open(leasep))["gap"]; lg = lambda m: print(m, file=sys.stderr, flush=True)
        tstr = re.search(r"Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)", gap["statement"]).group(1); T = int(tstr.split("*")[0]) * 2 ** 32 + int(tstr.split("+")[1])
        gates = witness14(T)
        if not gates: print("no 14-gate AND/OR witness found by lst", file=sys.stderr); sys.exit(2)
        src = replace_instance(open(tpl, encoding="utf-8").read(), gap, gates)
        F = face_lists(T); src, am = replace_faces(src, F); lg("faces %s kz %s" % ({l: len(v) for l, v in F.items()}, am))
        step = outp + ".step.lean"
        open(step, "w", encoding="utf-8").write(src); D = de.load(step)
        sp = floor_split(D, log=lg); src = replace_floor(src, sp); lg("floor split %s" % sp)
        open(step, "w", encoding="utf-8").write(src); D = de.load(step)
        ups = raise_lists(D); src = replace_grades(src, ups); lg("raised %s" % {"%d.%d.%d" % k: len(v) for k, v in sorted(ups.items())})
        open(step, "w", encoding="utf-8").write(src); D = de.load(step)
        blocks = {t: pick_blocks(D, grade_table(D, ups, t), t, log=lg) for t in (2, 3)}
        blocks[1], heavy = pack_keys(D, [e for e in D["cut3"] if e[0] != 0], 1, log=lg)
        src = replace_covers(src, dict(sorted(blocks.items())))
        open(outp, "w", encoding="utf-8").write(src); os.remove(step)
        for k in heavy:
            import dek_cuts; dek_cuts.main([outp, outp, "--gm", "gm1", "--key", str(k)])
        print("%s: %d bytes; faces %s, floor %s, covers %s, cut keys %s" % (outp, os.path.getsize(outp), {l: len(v) for l, v in F.items()}, sp, {t: len(b) for t, b in blocks.items()}, heavy))
        sys.exit(0)
    cmd, inp, outp = sys.argv[1:4]
    if cmd == "floor":
        sp = {int(x.split(":")[0]): int(x.split(":")[1]) for x in sys.argv[4].split(",")} if len(sys.argv) > 4 else None   # e.g. 1:4
        src = replace_floor(open(inp, encoding="utf-8").read(), sp)
        open(outp, "w", encoding="utf-8").write(src); print("%s: %d bytes" % (outp, len(src.encode())))
    elif cmd == "faces":
        src = open(inp, encoding="utf-8").read()
        T = int(re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", src).group(1)) * 2 ** 32 + int(re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", src).group(2))
        F = face_lists(T); src, am = replace_faces(src, F)
        open(outp, "w", encoding="utf-8").write(src)
        print("%s: %d bytes; faces %s, kz (a, mod) = %s" % (outp, len(src.encode()), {l: len(v) for l, v in F.items()}, am))
    elif cmd == "covers":
        import dek_engine as de
        D = de.load(inp); ups = raise_lists(D); lg = lambda m: print(m, file=sys.stderr, flush=True)
        blocks = {t: pick_blocks(D, grade_table(D, ups, t), t, log=lg) for t in (2, 3)}
        blocks[1], heavy = pack_keys(D, [e for e in D["cut3"] if e[0] != 0], 1, log=lg)
        src = replace_covers(D["src"], dict(sorted(blocks.items())))
        open(outp, "w", encoding="utf-8").write(src)
        for k in heavy:   # two-level cuts on each heavy key (dek_cuts reads and rewrites outp)
            import dek_cuts; dek_cuts.main([outp, outp, "--gm", "gm1", "--key", str(k)])
        print("%s: %d bytes; blocks %s" % (outp, len(src.encode()), {t: len(b) for t, b in blocks.items()}))
    elif cmd == "grades":
        import dek_engine as de
        D = de.load(inp); ups = raise_lists(D, log=lambda m: print(m, file=sys.stderr, flush=True))
        src = replace_grades(D["src"], ups)
        open(outp, "w", encoding="utf-8").write(src)
        print("%s: %d bytes; raised %s" % (outp, len(src.encode()), {"%d.%d.%d" % k: len(v) for k, v in sorted(ups.items())}))
