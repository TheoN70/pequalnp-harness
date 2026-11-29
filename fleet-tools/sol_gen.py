#!/usr/bin/env python3
"""sol_gen.py: Lean proof of a Table 2 unit ("six-input monotone f: every AND/OR/NOT circuit has an AND/OR one no larger")
from the "Sol" engine of the merged L_meta_46290 (David Li, dli7319, open-goat/pequalnp-proofs#51796), the engine other
handles use for Table 2 at m = 11-12 and one-NOT at M >= 14.

usage: python3 -I sol_gen.py <lease.json> <out.lean> [--clone DIR] [--rt "Z:L,Z:L,..."] [--witness FILE] [--diag] [--value]
--value (Orchestrator 2026-11-29): a six-input value unit ("... has an AND/OR/NOT circuit of fan-in two with at most VALUE
gates, and none smaller") whose table is monotone: k = M (the AND/OR size), any M from 2 to 12 on the same engine
(43480's; the two templates differ only in the root theorems): roots `chk [] rt 0 (M-1) t FF 1` for t < M give
`Imp [] 0 M`, and `ex_sol` (any AND/OR/NOT circuit) turns it into "every circuit has >= M gates" (lowerV); the M-gate
AND/OR witness gives upperV. Prints "k=M module=..." last. Exit 3: not monotone, M > 12, or no lease template.

Only the data lines of the template change; the engine and its proofs are kept verbatim. The instance is a function of
the truth table alone (checked bit for bit against 46290 and 46236): coordinates = the 64 rows, then the separating pairs
(t, f) with t true, f false: every edge t > f, plus (t, 0) and (t, max false point) for each minimal true t; listed by t
(X part, spacer after each t) then by f (Y part). rt = lower bounds for f with the inputs of Z fixed to 0 (|Z| <= 3,
restriction not constant), checked in the kernel by okE; default L = AND/OR size of the restriction - |Z| - 1 (the rule
of the two merged files, which sometimes use one less on |Z| = 3: lower an entry with --rt when its okE check fails).
M = 5-10 (Table 2, table2_tail): 43480's engine with its roots and size constants regenerated for M.
M (the AND/OR size, from `live` mode 0) picks the template: L_meta_46290 (M = 12, #51796) or L_meta_43480 (M = 11,
#51005), both by David Li, read from upstream/main of the clone (default $PENP/pequalnp-proofs).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
TEMPLATES = {12: ("L_meta_46290", "51796"), 11: ("L_meta_43480", "51005")}   # David Li (dli7319), merged upstream

def instance(T, n=6):
    R = 1 << n; tv = lambda a: T >> a & 1
    ones = [a for a in range(R) if tv(a)]
    mins = [a for a in ones if all(not tv(a ^ (1 << i)) for i in range(n) if a >> i & 1)]
    maxs = [a for a in range(R) if not tv(a) and all(tv(a | (1 << i)) for i in range(n) if not a >> i & 1)]
    P = set()
    for t in ones:
        P |= {(t, t ^ (1 << i)) for i in range(n) if t >> i & 1 and not tv(t ^ (1 << i))}
        if t in mins: P |= {(t, 0)} | {(t, f) for f in maxs}
    co = [(r, 0, "") for r in range(R)]
    for t in sorted({t for t, _ in P}):
        co += [(t, f, "A") for (u, f) in sorted(P) if u == t]; co.append((0, 0, "x"))
    for f in sorted({f for _, f in P}):
        co += [(t, f, "A") for (t, g) in sorted(P, key=lambda p: (p[1], p[0])) if g == f]; co.append((0, 0, "y"))
    NN = len(co)
    bits = lambda cond: sum(1 << c for c, x in enumerate(co) if cond(x))
    AA = bits(lambda x: x[2] == "A")
    sp = lambda fl, start: list(zip([start] + [c for c, x in enumerate(co) if x[2] == fl][:-1], [c for c, x in enumerate(co) if x[2] == fl]))
    segX = sp("x", R - 1)
    return dict(NN=NN, AA=AA, HX=bits(lambda x: x[2] == "x"), HY=bits(lambda x: x[2] == "y"),
                TG=AA | sum(1 << r for r in range(R) if tv(r)),
                raw=[sum(((a >> i & 1) << c) | ((b >> i & 1) << (NN + c)) for c, (a, b, _) in enumerate(co)) for i in range(n)],
                segX=segX, segY=sp("y", segX[-1][1]), mins=mins)

LIVE_S = int(os.environ.get("SOL_LIVE_S", 300))   # Orchestrator 2026-11-28: a M >= 14 unit spent ~6.5 min proving none <= 13

def live(tab, lo=0, hi=16):
    """exact AND/OR size and a least circuit of a 6-input monotone table (fleet-tools/live mode 0)"""
    cmd = [os.path.join(HERE, "live"), "%016x" % tab, "0x3f", "0", "0", str(lo), str(hi), "26"]
    o = None   # locally first, cut at SOL_LIVE_LOCAL_S (5 s): ~29 calls per sol_gen run took ~1.7 s each as rrun round trips, 51 s
    try:       # per fit round, while all 28 restrictions + M take ~1 s here (Orchestrator 2026-11-29: ~55 s overhead per round)
        o = subprocess.run(cmd, capture_output=True, text=True, timeout=float(os.environ.get("SOL_LIVE_LOCAL_S", "5"))).stdout
    except subprocess.TimeoutExpired: pass
    # then on the box while it is up (Table 2 M = 14 units took ~6 min of local live); exit 76 = box down, local as before
    if o is None and os.path.exists(os.path.join(HERE, "..", "master", "leases", "box")) and not os.environ.get("SSH_CONNECTION"):
        r = subprocess.run([os.path.join(HERE, "rrun.sh"), "-m", "2G", "-t", "%ss" % LIVE_S, "--"] + cmd, capture_output=True, text=True,
                           env={**os.environ, "RRUN_NOSYNC": "1"})
        if r.returncode != 76: o = r.stdout
    if o is None:
        try: o = subprocess.run(cmd, capture_output=True, text=True, timeout=LIVE_S).stdout
        except subprocess.TimeoutExpired: o = ""   # no answer in SOL_LIVE_S: M unknown, exit 3 (released other, re-offered)
    m = re.search(r"N=(\d+) FOUND", o)
    if not m and re.search(r"N=%d none" % hi, o): return hi + 1, None   # exact: none <= hi, so M >= hi + 1 (main prints ">= 14")
    if not m: return None, None
    wires = {sum(1 << a for a in range(64) if a >> i & 1): i for i in range(6)}
    gates = []
    for op, a, b, c in re.findall(r"(and|or) ([0-9a-f]{16}) ([0-9a-f]{16}) -> ([0-9a-f]{16})", o.split(m.group(0))[1] if False else o):
        a, b, c = int(a, 16), int(b, 16), int(c, 16)
        gates.append((op, wires[a], wires[b])); wires[c] = 6 + len(gates) - 1
    return int(m.group(1)), gates

def restr(T, Z): return sum((T >> (a & ~Z) & 1) << a for a in range(64))

def big(x):
    limbs = []
    while x: limbs.append(x & (2 ** 64 - 1)); x >>= 64
    return "([%s] : List Nat).foldr (fun x a => x + 18446744073709551616 * a) 0" % ", ".join(map(str, limbs or [0]))

def mono(m, var):
    return "(" + " && ".join(var(i) for i in range(6) if m >> i & 1) + ")"

def value_tail(src, sid, T, M, ng, stmt):
    """turn the Table 2 file (template 43480, M = 11 roots) into the value file for size M (see the usage)"""
    pre = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    a = src.index(pre + "theorem root_1 :")
    end = "lemma iroot_m1 : Imp [] 0 10 := imp_okE (Or.inl rfl) root_m1_ok ir\n"
    b = src.index(end) + len(end)
    # VALUE_ROOT_PARTS (default 1 below M = 12, 8 at 12): each root's chk cut over a cover of the MM = 214 row buckets
    # (mFull: every bucket in some part's mask, one part of phase 1), as sol13_gen's uniform split: smaller kernel checks
    G = int(os.environ.get("VALUE_ROOT_PARTS", "8" if M >= 12 else "1"))
    if G <= 1:
        roots = "".join(pre + "theorem root_%d : chk [] rt 0 %d %d FF 1 = false := by decide +kernel\n" % (t, M - 1, t) for t in range(M))
        use = "one root_%d"
    else:
        MMv = int(re.search(r"^def MM : ℕ := (\d+)$", src, re.M).group(1)); c = -(-MMv // G)
        P = [(sum(1 << r for r in range(a, min(a + c, MMv))), 0) for a in range(0, MMv, c)] + [(0, 1)]
        ps = ", ".join("((0x%x), %d)" % q for q in P)
        roots = ""
        for t in range(M):
            n = "root_%d" % t
            roots += "".join(pre + "theorem %sc%d : chk [] rt 0 %d %d (0x%x) %d = false := by decide +kernel\n" % (n, i, M - 1, t, h, ph) for i, (h, ph) in enumerate(P))
            roots += (pre + "theorem %sfull : mFull [%s] = true := by decide +kernel\n" % (n, ps)
                      + "lemma %s : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 %d %d p.1 p.2 = false := by\n" % (n, M - 1, t)
                      + "  refine ⟨[%s], %sfull, fun p hp => ?_⟩\n" % (ps, n)
                      + "  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n"
                      + "  rcases hp with " + " | ".join(["h"] * len(P)) + "\n" + "".join("  · subst h; exact %sc%d\n" % (n, i) for i in range(len(P))))
        use = "root_%d"
    roots += ("lemma iroot : Imp [] 0 %d := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n" % M
              + "".join(("  · exact " + use + "\n") % t for t in range(M)) + "  )\n")
    src = src[:a] + roots + src[b:]
    bn = src[src.index("theorem bridge_not"):src.index("def onWit")]
    bv = bn.replace("theorem bridge_not", "theorem bridgeV").replace(" (hnot : ∃ g ∈ gates, g.op = GateOp.not)", "")
    bv, n1 = re.subn(r"    Sol Z0 \(mz 0\) \(tz 0\) \(gates\.length - 1\) \(C \(mz 0\) \(WZ \[\] 0\)\) ∨\n    ∃ t, 1 ≤ t ∧ [^\n]*:= by\n",
                     "    Sol Z0 (mz 0) (tz 0) gates.length (C (mz 0) (WZ [] 0)) := by\n", bv)
    bv, n2 = re.subn(r"exact ex_sol_not \(mz 0\) gates init (.*) hD hnot ⟨o, hout⟩", r"exact ex_sol (mz 0) gates init \1 hD ⟨o, hout⟩", bv)
    assert n1 == 1 and n2 == 1 and "hnot" not in bv, (n1, n2)
    src, n3 = re.subn(r"^  rcases hg with rfl(?: \| rfl)* <;> simp$", "  rcases hg with " + " | ".join(["rfl"] * ng) + " <;> simp", src, flags=re.M)
    src = src.replace("⟨onWit, 16⟩", "⟨onWit, %d⟩" % (6 + ng - 1))
    assert n3 == 1
    fn = "(fun x : Fin 6 → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))" % T
    tail = (bv + pre + "theorem onTableCorrectV : ∀ x : Fin 6 → Bool, f x = (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel\n" % T
            + "theorem lowerV (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 %s t) : %d ≤ t := by\n" % (fn, M)
            + "  obtain ⟨⟨gs, o⟩, hC, hsize, hcorrect⟩ := h\n"
            + "  have hf : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x := fun x => (hcorrect x).trans (onTableCorrectV x).symm\n"
            + "  have hge : %d ≤ gs.length := by\n    by_contra hlt\n    exact iroot gs.length (by omega) (bridgeV gs o hC hf)\n" % M
            + "  change gs.length ≤ t at hsize\n  omega\n"
            + "theorem upperV : PEqualNP.MetaComplexity.HasCircuitSize 6 %s %d := by\n" % (fn, M)
            + "  refine ⟨⟨onWit, %d⟩, ?_, by decide, fun x => (onWitCorrect x).trans (onTableCorrectV x)⟩\n" % (6 + ng - 1)
            + "  intro g hg\n  obtain ⟨ho, hl⟩ := onWitBasis g hg\n"
            + "  exact ⟨by rcases ho with h | h <;> simp [h], hl⟩\n")   # FanInTwo: {and, or, not}
    i = src.index("end inst_data")
    src = src[:i] + tail + src[i:]
    j = src.index("open PEqualNP.Outside.%s_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in\ntheorem PEqualNP.Outside.%s :" % (sid, sid))
    return src[:j] + ("open PEqualNP.Outside.%s_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in\n"
                      "theorem PEqualNP.Outside.%s :\n  %s :=\n  ⟨upperV, lowerV⟩\n" % (sid, sid, stmt))

def table2_tail(src, M, ng):
    """Table 2 at AND/OR size M != 11 on template 43480 (M = 11): the roots chk [] rt 0 (M-1) t FF 1 for 1 <= t < M,
    okE (0, M-1), and the theorem's size constants follow M (Orchestrator 2026-11-29: the 20:50 wave had 114 units at M = 9-10)"""
    pre = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    a = src.index(pre + "theorem root_1 :")
    end = "lemma iroot_m1 : Imp [] 0 10 := imp_okE (Or.inl rfl) root_m1_ok ir\n"
    b = src.index(end) + len(end)
    roots = "".join(pre + "theorem root_%d : chk [] rt 0 %d %d FF 1 = false := by decide +kernel\n" % (t, M - 1, t) for t in range(1, M))
    roots += pre + "theorem root_m1_ok : okE [] rt (0, %d) = true := by decide +kernel\n" % (M - 1)
    roots += "lemma iroot_m1 : Imp [] 0 %d := imp_okE (Or.inl rfl) root_m1_ok ir\n" % (M - 1)
    src = src[:a] + roots + src[b:]
    src, n3 = re.subn(r"^  rcases hg with rfl(?: \| rfl)* <;> simp$", "  rcases hg with " + " | ".join(["rfl"] * ng) + " <;> simp", src, flags=re.M)
    assert n3 == 1
    j = src.index("open PEqualNP.Outside.")
    head, th = src[:j], src[j:]
    head = head.replace("⟨onWit, 16⟩", "⟨onWit, %d⟩" % (6 + ng - 1))
    reps = [("have hge : 11 ≤ gs.length", "have hge : %d ≤ gs.length" % M), ("gs.length < 10", "gs.length < %d" % (M - 1)),
            ("gs.length = 10", "gs.length = %d" % (M - 1)), ("(L := 11)", "(L := %d)" % M), ("t < 11", "t < %d" % M),
            ("⟨onWit, 16⟩", "⟨onWit, %d⟩" % (6 + ng - 1)), ("size = 11", "size = %d" % ng)]
    for o, n in reps:
        assert o in th, o
        th = th.replace(o, n)
    k = th.index("          interval_cases t\n") + len("          interval_cases t\n")
    e = th.index("    refine ⟨⟨onWit")
    th = th[:k] + "".join("          · exact one root_%d\n" % t for t in range(1, M)) + th[e:]
    return head + th

def main():
    leasep, outp = sys.argv[1:3]
    clone = sys.argv[sys.argv.index("--clone") + 1] if "--clone" in sys.argv else os.path.join(HERE, "..", "..", "pequalnp-proofs")
    gap = json.load(open(leasep))["gap"]
    sid = gap["id"].replace("-", "_")
    value = "--value" in sys.argv
    if value:
        m = re.search(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", gap.get("template") or "")
        if gap.get("kind") != "value" or not m: print("not a six-input value lease", file=sys.stderr); sys.exit(3)
        T = int(m.group(1)); tstr = "%d * 2 ^ 32 + %d" % (T >> 32, T & 0xffffffff)
        if not all(not T >> r & 1 or all(r >> i & 1 or T >> (r | 1 << i) & 1 for i in range(6)) for r in range(64)):
            print("table %d is not monotone: no Sol route" % T, file=sys.stderr); sys.exit(3)
        M, gates = live(T, hi=12)
        if M is None or gates is None: print("AND/OR size > 12 or unknown: no Sol value route", file=sys.stderr); sys.exit(3)
        if M > int(os.environ.get("VALUE_SOL_MAX", "12")): print("M = %d: above VALUE_SOL_MAX" % M, file=sys.stderr); sys.exit(3)
        if M < int(os.environ.get("VALUE_SOL_MIN", "9")): print("M = %d: value6_gen's route (k <= 8)" % M, file=sys.stderr); sys.exit(3)
        sid = "V_%s__k%d" % (gap["id"][2:].replace("-", "_"), M)
    else:
        tstr = re.search(r"Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)", gap["statement"]).group(1)
        T = int(tstr.split("*")[0]) * 2 ** 32 + int(tstr.split("+")[1])
        M, gates = live(T, hi=13)   # templates cover M = 11-13: none <= 13 -> exit 3 at once (was up to 16, ~7.5 min per M >= 14 unit)
    if "--witness" in sys.argv:
        gates = [tuple(g) for g in json.load(open(sys.argv[sys.argv.index("--witness") + 1]))]; M = len(gates)
    M_tpl = 11   # value: one engine for every M, roots regenerated below
    if not value and M == 13: os.execv(sys.executable, [sys.executable, "-I", os.path.join(HERE, "sol13_gen.py")] + sys.argv[1:])   # willakone's 49521 engine
    if M == 14 and gates is None: print("live hi=13 none: AND/OR size M >= 14; templates exist for M = 11-13 only", file=sys.stderr); sys.exit(3)
    T2MIN = int(os.environ.get("TABLE2_SOL_MIN", "5"))   # Table 2 below M = 11 (M 5, 7, 8, 9, 10 dry-compiled 2026-11-29): 43480's engine, roots and constants regenerated (table2_tail)
    if not value and M is not None and T2MIN <= M <= 10: M_tpl = 11
    elif not value and M not in TEMPLATES: print("AND/OR size M = %s; templates exist for M = %d-13 only" % (M, T2MIN), file=sys.stderr); sys.exit(3)
    else: M_tpl = M_tpl if value else M
    tid, pr = TEMPLATES[M_tpl]
    I = instance(T)
    Zs = [Z for Z in range(1, 64) if bin(Z).count("1") <= 3 and restr(T, Z) not in (0, 2 ** 64 - 1)]
    rt = {Z: max(0, live(restr(T, Z))[0] - bin(Z).count("1") - 1 - (bin(Z).count("1") >= 2)) for Z in Zs}   # one less from |Z| = 2: one compile instead of 3-4
    if "--rt" in sys.argv:
        for e in sys.argv[sys.argv.index("--rt") + 1].split(","):
            if e: z, l = e.split(":"); rt[int(z)] = int(l)
    rl = lambda k: "[%s]" % ", ".join("(%d, %d)" % (Z, rt[Z]) for Z in Zs if bin(Z).count("1") == k)
    src = subprocess.run(["git", "-C", clone, "show", "upstream/main:lean/PEqualNP/Outside/%s.lean" % tid],
                         capture_output=True, text=True, check=True).stdout
    old = re.search(r"theorem PEqualNP\.Outside\.(L_meta_\d+) :", src).group(1)
    otstr = re.search(r"Nat\.testBit \((\d+ \* 2 \^ 32 \+ \d+)\)", src).group(1)
    src = src.replace(old, sid).replace(otstr, tstr)
    def sub(pat, new):
        nonlocal src
        assert len(re.findall(pat, src, re.M)) == 1, pat
        src = re.sub(pat, lambda _: new, src, flags=re.M)
    B = {0: I["AA"], 1: I["HX"], 2: I["HY"], 11: I["TG"], **{3 + i: I["raw"][i] for i in range(6)}}
    for k, v in B.items(): sub(r"^def bigNat_%d : Nat := .*$" % k, "def bigNat_%d : Nat := %s" % (k, big(v)))
    sub(r"^def NN0 : Nat := \d+$", "def NN0 : Nat := %d" % I["NN"])
    sub(r"^def segsX0 : List \(ℕ × ℕ\) := .*$", "def segsX0 : List (ℕ × ℕ) := %s" % str(I["segX"]))
    sub(r"^def segsY0 : List \(ℕ × ℕ\) := .*$", "def segsY0 : List (ℕ × ℕ) := %s" % str(I["segY"]))
    for k in (1, 2, 3): sub(r"^def rt%d : List \(ℕ × ℕ\) := .*$" % k, "def rt%d : List (ℕ × ℕ) := %s" % (k, rl(k)))
    sub(r"^def f \(x : Fin 6 → Bool\) : Bool := .*$", "def f (x : Fin 6 → Bool) : Bool := " + " || ".join(mono(m, lambda i: "x %d" % i) for m in I["mins"]))
    sub(r"^def EF : ℕ := .*$", "def EF : ℕ := " + " ||| ".join(mono(m, lambda i: "rawP0.getD %d 0" % i).replace("&&", "&&&") for m in I["mins"]))
    sub(r"^def onWit : List Gate := .*$", "def onWit : List Gate := [%s]" % ", ".join("⟨.%s, [%d, %d]⟩" % g for g in gates))
    if value: src = value_tail(src, sid, T, M, len(gates), str(M).join(gap["template"].split("@@VALUE@@")))
    elif M != M_tpl: src = table2_tail(src, M, len(gates))
    if "--diag" in sys.argv:   # one kernel check per rt entry, so a failing one is named by its line (sol_fit.py)
        prev = {3: "[]", 2: "rt3", 1: "rt3 ++ rt2"}
        for k in (3, 2, 1):
            ex = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nexample : okE [] (pr (%s) %d) (%d, %d) = true := by decide +kernel -- RT %d %d\n"
                         % (prev[k], Z, Z, rt[Z], Z, rt[Z]) for Z in Zs if bin(Z).count("1") == k)
            anchor = re.search(r"^lemma i%d : .*$" % k, src, re.M).group(0)
            src = src.replace(anchor, anchor + "\n" + ex, 1)
    hdr = ("-- Engine copied verbatim from the merged %s by David Li (GitHub dli7319, open-goat/pequalnp-proofs#%s);\n" % (tid, pr) +
           "-- only the instance data, restriction bounds, target and witness are regenerated for this table (fleet-tools/sol_gen.py).\n")
    src = src.replace("import PEqualNP.Defs\n", "import PEqualNP.Defs\n" + hdr, 1)
    open(outp, "w", encoding="utf-8").write(src)
    print("wrote %s: NN=%d, M=%d, %d rt entries, %d bytes" % (outp, I["NN"], M, len(rt), len(src.encode())))
    if value: print("k=%d module=PEqualNP.Outside.%s" % (M, sid))

if __name__ == "__main__":
    main()
