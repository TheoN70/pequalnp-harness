#!/usr/bin/env python3
"""rep_value_gen.py: value units "n-by-n table T on one active row and one active column needs exactly VALUE gates" (one-a-side
Represents, ReadsBack 2n), signed (FanInTwo, AND/OR/NOT: the 5x5 family) or AND/OR only (Monotone2: the 6x6 family of
2026-12-01 17:40), on the live-set "CircP" engine of Ming-Chih Kao's merged V_meta_123906__k9 (#133031; open-goat/
pequalnp-proofs, Apache-2.0; the same engine as Anton Eklund's V_meta_123890__k10 #133210 and Hemmurs' L_meta_60536), copied
in templates/value_rep_kao_123906.lean. Per unit only data changes:
  P = |T| * |F| (every (true cell, false cell) pair: those sharing a row or a column first, then the others, each in row-major
  order), rows2P = the true cells then the false cells, bigNat_0..3 = 2^P - 1, 2^P, 2^2P - 1, 2^2P - 2^P, bigNat_4.. = the 2n
  row / column words over the 2P positions, NT (true: NOT allowed), the table, the witness circuit, k (upper k, lower k - 1).
The engine proves "no circuit of <= k - 1 gates" by one in-kernel `roots_ok` (k = 9 merged; larger k untested, may need the
sharded form of #133210). AND/OR: `NT := false`, the statement's Monotone2 and a glue lemma Monotone2 -> okGateN.

usage: rep_value_gen.py <lease.json> <out.lean> [--k K] [--circuit JSON]   (value lease: the gap's `template`; prints `k=K module=M`)
       rep_value_gen.py --demo        regenerates Kao's six merged k = 9 files byte for byte (with their own witnesses)
k: --k, else the least size of a circuit found (AND/OR: liverep exact; signed: circsat race down to UNSAT), witness from the same search.
Exit 0 written, 2 no circuit / k above REP_VALUE_KMAX (10), 3 not this family.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
TPL = os.path.join(HERE, "templates", "value_rep_kao_123906.lean")
TPL_SID, TPL_T, TPL_N, TPL_K = "V_meta_123906__k9", 16133351, 5, 9

TEMPLATE_RE = re.compile(r"\(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit,\s*PEqualNP\.MetaComplexity\.(FanInTwo|Monotone2) C ∧\s*"
                         r"PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧\s*C\.size ≤ @@VALUE@@ ∧\s*"
                         r"PEqualNP\.Represents\.Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\) C\) ∧")


def big(x):
    limbs = []
    while True:
        limbs.insert(0, x & (2 ** 64 - 1)); x >>= 64
        if not x: break
    s = hex(limbs[0])
    for l in limbs[1:]: s = "Nat.lor (Nat.shiftLeft (%s) 64) %s" % (s, hex(l))
    return s


def data(n, T):
    C = [(u, v) for u in range(n) for v in range(n)]
    Tc = [c for c in C if T >> (n * c[0] + c[1]) & 1]; Fc = [c for c in C if not T >> (n * c[0] + c[1]) & 1]
    near = [(a, b) for a in Tc for b in Fc if a[0] == b[0] or a[1] == b[1]]
    far = [(a, b) for a in Tc for b in Fc if a[0] != b[0] and a[1] != b[1]]
    prs = near + far; P = len(prs)
    pos = [a for a, _ in prs] + [b for _, b in prs]
    words = [sum(1 << k for k, (u, v) in enumerate(pos) if (u == j if j < n else v == j - n)) for j in range(2 * n)]
    return P, pos, words


def wit_line(c):
    g = ", ".join("⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, a))) for op, a in c["gates"])
    return "def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩" % (g, c["output"])


def render(sid, n, T, k, signed, circ, tpl=None):
    t = tpl if tpl is not None else open(TPL).read()
    P, pos, words = data(n, T)
    if P == 0: raise SystemExit("constant table")
    head, rest = t.split("def P : ℕ := ", 1)
    bigs = [2 ** P - 1, 2 ** P, 2 ** (2 * P) - 1, 2 ** (2 * P) - 2 ** P] + words
    head = re.sub(r"(def bigNat_\d+ : Nat := .*\n)+", "".join("def bigNat_%d : Nat := %s\n" % (i, big(x)) for i, x in enumerate(bigs)), head, count=1)
    rest = re.sub(r"^\d+\n", "%d\n" % P, rest, count=1)
    t = head + "def P : ℕ := " + rest
    t = t.replace("def NT : Bool := true", "def NT : Bool := %s" % ("true" if signed else "false"))
    t = re.sub(r"def rows2P : List \(Fin \d+ × Fin \d+\) := \[.*\]", "def rows2P : List (Fin %d × Fin %d) := [%s]" % (n, n, ",".join("(%d,%d)" % c for c in pos)), t)
    t = re.sub(r"def oneRow \(p : Fin \d+ × Fin \d+\)", "def oneRow (p : Fin %d × Fin %d)" % (n, n), t)
    i = t.index("def INP2P")
    a, b = t[:i], t[i:]
    b = re.sub(r"def INP2P : List ℕ := \[.*\]", "def INP2P : List ℕ := [%s]" % ",".join("bigNat_%d" % (4 + j) for j in range(2 * n)), b)
    b = re.sub(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := .*", "@@WIT@@", b)
    b = b.replace(str(TPL_T), "@@T@@")
    b = re.sub(r"\b8\b", "@@K1@@", b); b = re.sub(r"\b9\b", "@@K@@", b); b = re.sub(r"\b10\b", "@@N2@@", b); b = re.sub(r"\b5\b", "@@N@@", b)
    b = re.sub(r"rcases hg with (rfl \| )*rfl <;> simp", "rcases hg with %s <;> simp" % " | ".join(["rfl"] * len(circ["gates"])), b)
    if not signed:   # AND/OR: the statement's Monotone2, and Monotone2 -> okGateN for refute_core (NT = false)
        b = b.replace("PEqualNP.MetaComplexity.FanInTwo", "PEqualNP.MetaComplexity.Monotone2")
        b = re.sub(r"\(fun g hg => ⟨\(hC g hg\)\.1, \(hC g hg\)\.2, by simp \[[^\]]*\]⟩\)",
                   "(fun g hg => by\n    obtain ⟨h1, h2⟩ := hC g hg\n    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1\n"
                   "    refine ⟨?_, h2, fun _ => ?_⟩ <;> rcases h1 with h | h <;> simp [h])", b)
    b = (b.replace("@@WIT@@", wit_line(circ)).replace("@@T@@", str(T)).replace("@@K1@@", str(k - 1)).replace("@@K@@", str(k))
          .replace("@@N2@@", str(2 * n)).replace("@@N@@", str(n)))
    return (a + b).replace(TPL_SID, sid)


# ---- "at most one NOT" (notCount C <= 1 on both sides): koolkao's merged-shape file V_meta_124873__k11 (#135831, k = 11, 112 KB, Apache-2.0) is the same
# CircP engine in signed mode plus three additions: the `notCount` conjunct on both sides, `wit_nots : notCount wit <= 1`, and a root split
# (all_step / rk0_* / rk1_*, `expand_refute`) that keeps 6x6 k = 11 under memory (unsplit it peaked at 13.1 GB). The lower bound is the unrestricted
# signed one (the kernel proves no circuit of <= k - 1 gates with any number of NOTs), so k must be the signed minimum and the witness have <= 1 NOT. ----
TPL_NC = os.path.join(HERE, "templates", "value_rep_koolkao_124873.lean")
NC_SID, NC_T, NC_N, NC_K = "V_meta_124873__k11", 8729710586, 6, 11
OPT2 = "set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n"


def rk_text(k, R, plan):
    """The root block (all_step .. roots_ok) of V_meta_124873: `plan` = [(start, count, exp)] contiguous ranges of ROOTS covering 0..R, exp = None
    (one check) or (n_children, [chunk sizes]) for a single root cut into its `expand (k-2)` children (guard, chunks, expand_refute)."""
    K1, K2, K3 = k - 1, k - 2, k - 3
    t = ("theorem all_step {α : Type} (l : List α) (p : α → Bool) (i m : ℕ) (h1 : ((l.drop i).take m).all p = true)\n"
         "    (h2 : (l.drop (i + m)).all p = true) : (l.drop i).all p = true := by\n  have h := List.take_append_drop m (l.drop i)\n"
         "  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl\n"
         "theorem all_nil_of {α : Type} (l : List α) (p : α → Bool) (h : l.isEmpty = true) : l.all p = true := by\n  cases l with\n  | nil => rfl\n  | cons a t => cases h\n")
    pK1 = "(fun l => !nopt %d l)" % K1; e = 0
    for j, (a, m, exp) in enumerate(plan):
        L = "((ROOTS.drop %d).take %d)" % (a, m)
        if exp is None:
            t += OPT2 + "theorem rk0_%d : %s.all %s = true := by decide +kernel\n" % (j, L, pK1); continue
        assert m == 1; n, chunks = exp; E = "(expand %d %s)" % (K2 + 0, L); pK2 = "(fun l => !nopt %d l)" % K2
        nm = "rk1" if e == 0 else "rk1e%d" % e
        t += OPT2 + "theorem rk0_%d_g : %s.all (fun ws => !(ws == [M60])) = true := by decide +kernel\n" % (j, L)
        pos = 0; names = []
        for c, z in enumerate(chunks):
            t += OPT2 + "theorem %s_%d : (%s.drop %d).take %d).all %s = true := by decide +kernel\n" % (nm, c, "(" + E, pos, z, pK2)
            names.append((pos, z, "%s_%d" % (nm, c))); pos += z
        assert pos <= n
        t += OPT2 + "theorem %s_end : (%s.drop %d).isEmpty = true := by decide +kernel\n" % (nm, E, n)
        term = "(all_nil_of (%s.drop %d) %s %s_end)" % (E, n, pK2, nm)
        for pos, z, nme in reversed(names): term = "(all_step %s %s %d %d %s %s)" % (E, pK2, pos, z, nme, term)
        t += "set_option maxRecDepth 100000 in\ntheorem %s : %s.all %s = true :=\n  %s\n" % (nm, E, pK2, term)
        t += "set_option maxRecDepth 100000 in\ntheorem rk0_%d : %s.all %s = true :=\n  expand_refute %d %s rk0_%d_g %s\n" % (j, L, pK1, K3, L, j, nm)
        e += 1
    t += OPT2 + "theorem rk0_end : (ROOTS.drop %d).isEmpty = true := by decide +kernel\n" % R
    term = "(all_nil_of (ROOTS.drop %d) %s rk0_end)" % (R, pK1)
    for j, (a, m, exp) in reversed(list(enumerate(plan))): term = "(all_step ROOTS %s %d %d rk0_%d %s)" % (pK1, a, m, j, term)
    t += "set_option maxRecDepth 100000 in\ntheorem rk0 : ROOTS.all %s = true :=\n  %s\n" % (pK1, term)
    t += "lemma roots_ok : ROOTS.all %s = true := rk0\n" % pK1
    return t


def render_nc(sid, n, T, k, circ, rk, tpl=None):
    """The notCount file for an n x n table T (signed, <= 1 NOT) with witness `circ` and root block `rk` (rk_text(...))."""
    t = tpl if tpl is not None else open(TPL_NC).read()
    P, pos, words = data(n, T)
    head, rest = t.split("def P : ℕ := ", 1)
    bigs = [2 ** P - 1, 2 ** P, 2 ** (2 * P) - 1, 2 ** (2 * P) - 2 ** P] + words
    head = re.sub(r"(def bigNat_\d+ : Nat := .*\n)+", "".join("def bigNat_%d : Nat := %s\n" % (i, big(x)) for i, x in enumerate(bigs)), head, count=1)
    rest = re.sub(r"^\d+\n", "%d\n" % P, rest, count=1)
    t = head + "def P : ℕ := " + rest
    t = re.sub(r"def rows2P : List \(Fin \d+ × Fin \d+\) := \[.*\]", "def rows2P : List (Fin %d × Fin %d) := [%s]" % (n, n, ",".join("(%d,%d)" % c for c in pos)), t)
    t = re.sub(r"def oneRow \(p : Fin \d+ × Fin \d+\)", "def oneRow (p : Fin %d × Fin %d)" % (n, n), t)
    i = t.index("def INP2P"); a, b = t[:i], t[i:]
    b = re.sub(r"def INP2P : List ℕ := \[.*\]", "def INP2P : List ℕ := [%s]" % ",".join("bigNat_%d" % (4 + j) for j in range(2 * n)), b)
    x0 = b.index("theorem all_step"); x1 = b.index("lemma roots_ok : ROOTS.all"); x1 = b.index("\n", x1) + 1
    b = b[:x0] + "@@RK@@\n" + b[x1:]
    b = re.sub(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := .*", "@@WIT@@", b)
    b = b.replace(str(NC_T), "@@T@@")
    for old, ph in ((12, "@@N2@@"), (11, "@@K@@"), (10, "@@K1@@"), (6, "@@N@@")): b = re.sub(r"(?<![\w.])%d(?![\w])" % old, ph, b)
    b = re.sub(r"rcases hg with (rfl \| )*rfl <;> simp", "rcases hg with %s <;> simp" % " | ".join(["rfl"] * len(circ["gates"])), b)
    b = (b.replace("@@RK@@\n", rk).replace("@@WIT@@", wit_line(circ)).replace("@@T@@", str(T)).replace("@@K@@", str(k)).replace("@@K1@@", str(k - 1))
          .replace("@@N2@@", str(2 * n)).replace("@@N@@", str(n)))
    return (a + b).replace(NC_SID, sid)


# ---- the root-split fit for the notCount file: each root check is one kernel check `decide +kernel`; a range of roots or a chunk of a root's
# `expand` children that does not fit the memory cap (peak RSS <= NC_PEAK_KB, mapped oleans included; the checker allows 6.5 GB) is cut in halves,
# each test compiled alone on the box (prefix + that theorem); a single root that fails is cut into its children (expand_refute). ----
NC_PEAK_KB = int(os.environ.get("NC_PEAK_KB", 5_300_000))


def nc_prefix(sid, n, T, k, circ):
    return render_nc(sid, n, T, k, circ, "@@CUT@@").split("@@CUT@@")[0]


def nc_run(sid, pre, tests, workdir, tag, log):
    """tests = {key: theorem text}: compile each alone on the box; {key: peak_kb or None (failed)}."""
    from grayboy_gen import box_compile
    paths = {}
    for i, (key, thm) in enumerate(tests.items()):
        path = os.path.join(workdir, "%s_%s_%03d.lean" % (sid, tag, i))
        open(path, "w").write(pre + OPT2 + thm + "\n"); paths[path] = key   # the prefix is inside `namespace .. CircP`: no `end` (EOF closes it)
    outs = box_compile(list(paths), mem="10G", tmo="25m")
    if outs is None: raise SystemExit("box unreachable")
    res = {}
    for pth, out in outs.items():
        fin = re.search(r"Maximum resident set size \(kbytes\): (\d+)", out); st = re.search(r"Exit status: (\d+)", out)
        good = bool(fin and st and st[1] == "0" and "error:" not in out and int(fin[1]) <= NC_PEAK_KB)
        res[paths[pth]] = int(fin[1]) if good else None
    log("%s: %d tests, %d failed" % (tag, len(tests), sum(v is None for v in res.values())))
    return res


def thm_range(k, a, m): return "theorem t : ((ROOTS.drop %d).take %d).all (fun l => !nopt %d l) = true := by decide +kernel" % (a, m, k - 1)


def thm_chunk(k, a, s, z): return "theorem t : (((expand %d ((ROOTS.drop %d).take 1)).drop %d).take %d).all (fun l => !nopt %d l) = true := by decide +kernel" % (k - 2, a, s, z, k - 2)


NC_ROOTS = int(os.environ.get("NC_ROOTS", 32))     # upper bound on len ROOTS (13 for koolkao's 6x6 k = 11): singles past the end are empty, trivially true
NC_KIDS_G, NC_KIDS_M = int(os.environ.get("NC_KIDS_G", 16)), int(os.environ.get("NC_KIDS_M", 8))   # children of a heavy root: M chunks of G (> 54 in his)


def fit_nc_roots(sid, n, T, k, circ, workdir, log=print, maxrounds=10):
    """(R, plan) for rk_text, R an upper bound on len ROOTS (no #eval: the interpreter needs > 15 min on ROOTS): every single root alone, runs of
    passing roots merged (halved while a merge does not fit), a failing single root cut into chunks of its `expand` children (halved the same way).
    The ends `ROOTS.drop R` / `(expand ..).drop n` are `isEmpty` checks, tested with the first round."""
    pre = nc_prefix(sid, n, T, k, circ); R = NC_ROOTS
    t0 = {("r", i, 1): thm_range(k, i, 1) for i in range(R)}; t0[("end",)] = "theorem t : (ROOTS.drop %d).isEmpty = true := by decide +kernel" % R
    res = nc_run(sid, pre, t0, workdir, "s", log)
    if res[("end",)] is None: raise SystemExit("ROOTS has more than %d elements (NC_ROOTS)" % R)
    bad = [i for i in range(R) if res[("r", i, 1)] is None]
    segs, i = [], 0
    while i < R:
        if i in bad: i += 1; continue
        j = i
        while j < R and j not in bad: j += 1
        segs.append((i, j - i)); i = j
    done = [sg for sg in segs if sg[1] == 1]; pending = [sg for sg in segs if sg[1] > 1]
    for rnd in range(maxrounds):
        if not pending: break
        r = nc_run(sid, pre, {("r",) + sg: thm_range(k, *sg) for sg in pending}, workdir, "m%d" % rnd, log); nxt = []
        for sg in pending:
            if r[("r",) + sg] is not None: done.append(sg); continue
            h = sg[1] // 2; nxt += [(sg[0], h), (sg[0] + h, sg[1] - h)]
        done += [x for x in nxt if x[1] == 1]; pending = [x for x in nxt if x[1] > 1]   # singles already passed in round 0
    else: raise SystemExit("root ranges did not converge")
    G, MC = NC_KIDS_G, NC_KIDS_M; kid_n = G * MC
    chunk_pending = {a: [(x, G) for x in range(0, kid_n, G)] for a in bad}; done_c = {a: [] for a in bad}
    for rnd in range(maxrounds):
        todo = {("c", a) + c: thm_chunk(k, a, *c) for a in bad for c in chunk_pending[a]}
        if rnd == 0: todo.update({("kend", a): "theorem t : ((expand %d ((ROOTS.drop %d).take 1)).drop %d).isEmpty = true := by decide +kernel" % (k - 2, a, kid_n) for a in bad})
        if not todo: break
        r = nc_run(sid, pre, todo, workdir, "c%d" % rnd, log)
        for a in bad:
            if rnd == 0 and r[("kend", a)] is None: raise SystemExit("root %d has more than %d children (NC_KIDS_G / NC_KIDS_M)" % (a, kid_n))
            nxt = []
            for c in chunk_pending[a]:
                if r[("c", a) + c] is not None: done_c[a].append(c)
                elif c[1] == 1: raise SystemExit("root %d: child %d alone does not fit" % (a, c[0]))
                else: h = c[1] // 2; nxt += [(c[0], h), (c[0] + h, c[1] - h)]
            chunk_pending[a] = nxt
    else: raise SystemExit("root children did not converge")
    plan = sorted([(a, m, None) for (a, m) in done] + [(a, 1, (kid_n, [z for _, z in sorted(done_c[a])])) for a in bad])
    return R, plan


def search(n, T, signed, kmax):
    """(k, circuit): the least size found. AND/OR: liverep (exact); signed: circsat race from the AND/OR size down."""
    import autosolve as A, circuit2lean as c2l
    best = None
    for kk in range(1, kmax + 1):
        c = A.liverep(n, n, T, kk, 60)
        if c is None: break
        if c is not False: best = c; break
    if not signed: return (len(best["gates"]), best) if best else (None, None)
    pts = c2l.one_a_side(n, n, T); table = sum(1 << r for r, v in pts if v); rows = [r for r, _ in pts]
    if best is None:   # no AND/OR circuit within kmax: the signed race at kmax itself first
        c = A.race_circsat(2 * n, kmax, table, rows, False, 6, 90)
        if c is None or c == "timeout": return None, None
        best = c
    k = len(best["gates"])
    while k > 1:
        c = A.race_circsat(2 * n, k - 1, table, rows, False, 6, 90)
        if c == "timeout": return None, None   # k - 1 neither found nor refuted: k is not known minimal, no claim
        if c is None: break                    # UNSAT at k - 1: k is the signed value
        best, k = c, len(c["gates"])
    return (len(best["gates"]), best) if best else (None, None)


TEMPLATE_NC_RE = re.compile(r"\(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit,\s*PEqualNP\.MetaComplexity\.FanInTwo C ∧\s*PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧\s*"
                            r"PEqualNP\.NotBracket\.notCount C ≤ 1 ∧\s*C\.size ≤ @@VALUE@@ ∧\s*PEqualNP\.Represents\.Represents \(fun (?:\(i : Fin (\d+)\) \(j : Fin \d+\)|\(?i j : Fin (\d+)\)?) => "
                            r"Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\) C\) ∧")


def n_nots(circ): return sum(1 for op, _ in circ["gates"] if str(op).lower() == "not")


def main_nc(a, gid, m):
    """notCount (<= 1 NOT) value unit: k and a witness with <= 1 NOT (--circuit, else the signed search), root-split fit on the box, render."""
    import tempfile, shutil
    from gen_common import write, die, OTHER, NOTHING
    from grayboy_gen import take_slot
    n = int(m[2] or m[3]); T = int(m[4])
    if int(m[1]) != 2 * n or int(m[5]) != n: die(OTHER, "%s: not the n x n one-a-side shape" % gid)
    kmax = int(os.environ.get("NC_KMAX", 11))
    circ = json.loads(a[a.index("--circuit") + 1]) if "--circuit" in a else None
    k = int(a[a.index("--k") + 1]) if "--k" in a else None
    if circ is None:
        k2, circ = search(n, T, True, kmax + 1)
        if circ is None: die(NOTHING, "%s: no circuit of <= %d gates found" % (gid, kmax + 1))
        k = k or k2
    k = k or len(circ["gates"])
    if n_nots(circ) > 1: die(NOTHING, "%s: the witness has %d NOT gates (> 1)" % (gid, n_nots(circ)))
    if k > kmax: die(NOTHING, "%s: k = %d above NC_KMAX %d" % (gid, k, kmax))
    sid = "V_%s__k%d" % (gid.replace("-", "_").replace("L_", "", 1), k)
    slot = take_slot(name="repnot")
    if slot is None: die(NOTHING, "%s: repnot busy: every run slot is taken (REPNOT_PAR)" % gid)
    wd = tempfile.mkdtemp(prefix="nc_", dir=os.path.dirname(os.path.abspath(a[1])) or ".")
    try:
        R, plan = fit_nc_roots(sid, n, T, k, circ, wd, log=lambda x: print(x, file=sys.stderr))
        out = render_nc(sid, n, T, k, circ, rk_text(k, R, plan))
    except SystemExit as e: die(NOTHING, "%s: root fit failed: %s" % (gid, e))
    finally: shutil.rmtree(wd, ignore_errors=True)
    write(a[1], out); print("k=%d module=PEqualNP.Outside.%s" % (k, sid))


def main(a):
    from gen_common import write, die, OTHER, NOTHING
    d = json.load(open(a[0], encoding="utf-8")); gg = d.get("gap", d)   # a value lease has `template`, no `statement`
    class G: pass
    g = G(); g.id = str(gg.get("id", "")); raw = gg.get("template") or gg.get("statement") or ""
    if not re.fullmatch(r"L-[a-z]+-\d+", g.id): die(OTHER, "bad lease JSON")
    mn = TEMPLATE_NC_RE.search(re.sub(r"\s+", " ", raw).replace("( ", "(")) or TEMPLATE_NC_RE.search(raw)
    if mn: return main_nc(a, g.id, mn)
    m = TEMPLATE_RE.search(re.sub(r"\s+", " ", raw).replace("( ", "(")) or TEMPLATE_RE.search(raw)
    if not m or m[3] != m[4] or m[3] != m[6] or int(m[2]) != 2 * int(m[3]): die(OTHER, "%s: not the one-a-side value family" % g.id)
    signed, n, T = m[1] == "FanInTwo", int(m[3]), int(m[5])
    kmax = int(os.environ.get("REP_VALUE_KMAX", 10))   # k = 10 (6x6, P = 308) 5.6 GB; k = 11 13.1 GB: over the 12G local check
    circ = json.loads(a[a.index("--circuit") + 1]) if "--circuit" in a else None
    k = int(a[a.index("--k") + 1]) if "--k" in a else None
    if circ is None:
        k2, circ = search(n, T, signed, kmax + 1)
        if circ is None: die(NOTHING, "%s: no circuit of <= %d gates found" % (g.id, kmax + 1))
        k = k or k2
    if k > kmax: die(NOTHING, "%s: k = %d above REP_VALUE_KMAX %d" % (g.id, k, kmax))
    sid = "V_%s__k%d" % (g.id.replace("-", "_").replace("L_", "", 1), k)
    write(a[1], render(sid, n, T, k, signed, circ))
    print("k=%d module=PEqualNP.Outside.%s" % (k, sid))


def demo():
    import subprocess
    clone = os.path.join(HERE, "..", "..", "pequalnp-proofs")
    tpl = open(TPL).read(); n_ok = 0
    for sid in ("V_meta_123651__k9", "V_meta_123713__k9", "V_meta_123810__k9", "V_meta_123906__k9", "V_meta_123923__k9", "V_meta_123953__k9"):
        ref = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % sid], capture_output=True, text=True).stdout
        if not ref: print("skip %s (not on upstream/main here)" % sid); continue
        T = int(re.search(r"lemma hGOAL_eq : enc \(rows2P\.map \(fun p => \((\d+) : ℕ\)", ref)[1])
        w = re.search(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := ⟨\[(.*)\], (\d+)⟩", ref)
        gates = [[op, [int(x) for x in args.split(",")]] for op, args in re.findall(r"GateOp\.(\w+), \[([\d, ]+)\]⟩", w[1])]
        out = render(sid, 5, T, 9, True, {"gates": gates, "output": int(w[2])}, tpl)
        assert out == ref, "%s differs at char %d" % (sid, next(i for i, (x, y) in enumerate(zip(out, ref)) if x != y))
        n_ok += 1
    assert n_ok >= 1
    ref = open(TPL_NC).read(); w = re.search(r"def wit : PEqualNP\.CircuitLowerBounds\.Circuit := ⟨\[(.*)\], (\d+)⟩", ref)   # koolkao's notCount file, from its own data
    gates = [[op, [int(x) for x in args.split(",")]] for op, args in re.findall(r"GateOp\.(\w+), \[([\d, ]+)\]⟩", w[1])]
    assert render_nc(NC_SID, NC_N, NC_T, NC_K, {"gates": gates, "output": int(w[2])}, rk_text(11, 13, [(0, 1, (54, [24, 30])), (1, 12, None)]), ref) == ref, "124873 not rebuilt"
    print("rep_value_gen demo ok (%d merged files regenerated byte for byte, + koolkao's notCount file)" % n_ok)


if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
