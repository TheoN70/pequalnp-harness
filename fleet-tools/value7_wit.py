#!/usr/bin/env python3
"""value7_wit.py: witness-only pre-pass for the seven-input value family (Orchestrator 2026-11-30 08:3x: lst took ~1/3 of
each leased unit's time). For every OFFERABLE monotone 7-input table of the saved board, best points first, with no
witness yet (master/leases/value7/<T>.json) and no bad verdict in value7_k.tsv, value7_gen.py runs on the remote box
in ONE rrun.sh --here job per tier (xargs -P j, default 28) and its AND/OR witness is kept as master/leases/value7/<T>.json,
which autosolve's value7 branch passes to value7_gen (--witness): the same file, no lst at lease time. No compile and no
value7_k.tsv line (value7_cache.py keeps judging); a witness of k > VALUE7_KMAX (11) is not kept (it would skip
value7_gen's k guard): the table gets a `big` line instead, so board_watch never offers it unless value7_cache compiles it ok. Box down: nothing (local cores belong to the checks).
  python3 -I fleet-tools/value7_wit.py [-j 28] [--max 200] [--board FILE]        python3 -I fleet-tools/value7_wit.py --demo
"""
import json, os, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
import re
from value7_gen import monotone, TITLE
# Table 2 on seven inputs (Harness4 2026-11-30, ~1,100 units, table2_7_gen.py on the same engine): its tables get the same
# witness; no value_max there, so vm = 16 and no gtmax line (value7_k.tsv is keyed by table only: Harness2)
TITLE27 = re.compile(r"^Increasing seven-input function with table (\d+): each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger$")
def tmatch(title): return TITLE.match(title) or TITLE27.match(title)
L = os.path.join(HERE, "..", "master", "leases"); WD = os.path.join(L, "value7")
BAD = ("fail", "nomono", "nocole", "nowit", "nowit11q", "nowit11", "nowit11b", "big", "heavy", "gtmax")
# Two tiers (Orchestrator 2026-11-30: a pass of the 4 x 30 s race took 841 s for 200 tables, 8 % hits, while fresh tables waited):
#   tier 1, every pass first: fresh tables (no verdict / err), quick sweep G = min(value_max, 11), 1 seed x 8 s, j at once; miss: nowit11q
#   tier 2, only when tier 1 is empty: nowit11q and old nowit tables, 4 seeds x 30 s raced, j // 4 at once, at most SLOW_MAX (56); miss: nowit11
#   retry, after tier 2, once: nowit11 older than V7_RETRY_MIN (30) min, 4 seeds x 90 s; miss: nowit11b for good
SLOW_MAX = int(os.environ.get("V7_SLOW_MAX", "56"))
RETRY_MIN = int(os.environ.get("V7_RETRY_MIN", "30"))   # a "nowit11" table is retried once, after this, with LST_TOP_S 90

def log(*a): print(*a, file=sys.stderr, flush=True)

def verdicts(when=False):
    d = {}
    try:
        for l in open(os.path.join(L, "value7_k.tsv")):
            t = l.split()
            if len(t) >= 2: d[t[0]] = (t[1], t[-1]) if when else t[1]
    except OSError: pass
    return d

def by_verdict(board, have, states, min_age=0, now=None):   # offerable monotone tables whose last verdict is in states, older than min_age s
    now = now or time.time(); v = verdicts(True); out = []
    for x in board.get("gaps", []):
        m = tmatch(x.get("title", ""))
        if not m or x.get("offerable") is not True: continue
        T = int(m[1]); st = v.get(str(T))
        if not st or st[0] not in states or str(T) in have or not monotone(T): continue
        if min_age:
            try: age = now - time.mktime(time.strptime(st[1], "%Y-%m-%dT%H:%M:%SZ")) + time.timezone
            except ValueError: continue
            if age < min_age: continue
        out.append((-(x.get("points") or 0), T, x.get("value_max") if type(x.get("value_max")) is int else 16))
    return [(T, vm) for _, T, vm in sorted(out)]

def retries(board, have, now=None): return by_verdict(board, have, ("nowit11",), RETRY_MIN * 60, now)

def todo(board, v, have):
    out = []; vms = {}
    for x in board.get("gaps", []):
        m = tmatch(x.get("title", ""))
        if not m or x.get("offerable") is not True: continue
        T = int(m[1])
        if str(T) in have or v.get(str(T)) in BAD or not monotone(T): continue
        # newest L-meta id first, across value7 and table2-7 (Orchestrator 2026-11-30: value7 is 84% taken by others at lease
        # time, table2-7 is fresh; Master orders the board the same way), points as the tie-break
        nid = int((re.search(r"(\d+)$", x.get("id") or "") or [0, 0])[1])
        out.append((-nid, -(x.get("points") or 0), T))
        if TITLE.match(x.get("title", "")):   # value_max per table: the smallest of its value ids (Harness2); table2-7 ids only: 16
            vm = x.get("value_max") if type(x.get("value_max")) is int else 16
            vms[T] = min(vms.get(T, vm), vm)
    seen, res = set(), []
    for _, _, T in sorted(out):   # a table ranks by its newest id (the first seen)
        if T not in seen: seen.add(T); res.append((T, vms.get(T, 16)))
    return res

def judge(T, vm, wit, miss="nowit11"):
    """verdict for one witness file: kept as master/leases/value7/<T>.json, or a gtmax / big / nowit11q / nowit11 / nowit11b line"""
    if not os.path.exists(wit):   # lst found no AND/OR circuit <= 11 at this tier: the tier's miss verdict (board_watch offers none)
        with open(os.path.join(L, "value7_k.tsv"), "a") as f:
            f.write("%d %s - - - %s\n" % (T, miss, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        return "none"
    try: g = json.load(open(wit))
    except ValueError: return "none"
    if len(g) > vm:   # AND/OR size above the desk's value_max: NOT saves gates, k = AND/OR size is false (107388: 11 > 10)
        with open(os.path.join(L, "value7_k.tsv"), "a") as f:
            f.write("%d gtmax %d - - %s\n" % (T, len(g), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        return "gtmax%d" % len(g)
    if len(g) > int(os.environ.get("VALUE7_KMAX", "11")):   # Orchestrator 2026-11-30: never leased only to be released; value7_cache
        with open(os.path.join(L, "value7_k.tsv"), "a") as f:   # measures "big" again (a compiled ok overrides it)
            f.write("%d big %d - - %s\n" % (T, len(g), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        return "big%d" % len(g)
    os.replace(wit, os.path.join(WD, "%d.json" % T)); return "k%d" % len(g)

def batch(ts, d, par, env=""):
    """one rrun --here job for the whole batch (Master 2026-11-30 09:45: 733 offered, 34 with a witness; one rrun per
    table, -j 8, made ~21 tables/min): xargs -P par value7_gen runs on the box, the witnesses come back in d"""
    open(os.path.join(d, "tables.txt"), "w").write("".join("%d\n" % T for T, _ in ts))
    gen = os.path.join(HERE, "value7_gen.py")
    sh = ("xargs -a tables.txt -P %d -I{} sh -c '%s %s -I %s --table {} --id L-meta-1 --witness-out {}.json /tmp/v7w_{}.lean"
          " >/dev/null 2>&1; rm -f /tmp/v7w_{}.lean'" % (par, env, sys.executable, gen))
    r = subprocess.run([os.path.join(HERE, "rrun.sh"), "--here", "-m", "16G", "-t", "30m", "--", "sh", "-c", sh],
                       cwd=d, capture_output=True, text=True, env=dict(os.environ, RRUN_NOSYNC="1"))
    return r.returncode

def main(a):
    os.environ["RRUN_BG"] = "1"   # pre-lease cache jobs: logged rrun-bg / rcompile-bg, box_auto's idle clock skips them (Orchestrator 2026-11-30)
    if a == ["--demo"]:
        b = {"gaps": [{"title": "The 7-input function with table 340282365574059700407286202046028447744 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 102},
                      {"title": "The 7-input function with table 340282366920938363131533567160894881792 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 120},
                      {"title": "The 7-input function with table 3 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 172},
                      {"title": "The 7-input function with table 340282224389164615305844989632758939648 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 130},
                      {"title": "The 7-input function with table 340282366920920324872160086248258535424 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": False, "points": 200}]}
        r = todo(b, {"340282224389164615305844989632758939648": "fail"}, {"340282365574059700407286202046028447744"})
        assert r == [(340282366920938363131533567160894881792, 16)], r   # non-monotone, judged bad, witness kept, not offerable: skipped
        for st in ("nowit", "nowit11q", "nowit11", "nowit11b"):   # never tier 1
            assert not [r for r in todo(b, {"340282366920938363131533567160894881792": st}, set()) if r[0] == 340282366920938363131533567160894881792], st
        bi = {"gaps": [{"id": "L-meta-100", "title": b["gaps"][0]["title"], "offerable": True, "points": 170},
                       {"id": "L-meta-114407", "title": "Increasing seven-input function with table 311916375787268083700097033990675417224: each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger", "offerable": True, "points": 39}]}
        assert [T for T, _ in todo(bi, {}, set())] == [311916375787268083700097033990675417224, 340282365574059700407286202046028447744]   # newest id first, either family
        bi["gaps"] += [{"id": "L-meta-120000", "title": b["gaps"][0]["title"], "offerable": True, "points": 100, "value_max": 10},
                       {"id": "L-meta-90", "title": b["gaps"][0]["title"], "offerable": True, "points": 100, "value_max": 12}]
        assert todo(bi, {}, set()) == [(340282365574059700407286202046028447744, 10), (311916375787268083700097033990675417224, 16)]   # newest id of the table; smallest value_max
        global L
        with tempfile.TemporaryDirectory() as dd:
            L0, L = L, dd
            T2 = "340282366920938363131533567160894881792"
            open(os.path.join(dd, "value7_k.tsv"), "w").write("%s nowit11 - - - %s\n" % (T2, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 3600))))
            assert retries(b, set()) == [(int(T2), 16)]                                   # an hour old: retried
            open(os.path.join(dd, "value7_k.tsv"), "a").write("%s nowit11 - - - %s\n" % (T2, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
            assert retries(b, set()) == []                                                # fresh: not yet
            open(os.path.join(dd, "value7_k.tsv"), "a").write("%s nowit11q - - - x\n" % T2)
            assert by_verdict(b, set(), ("nowit11q", "nowit")) == [(int(T2), 16)] and retries(b, set()) == []   # quick miss: slow tier
            L = L0
        print("value7_wit demo ok"); return
    j = int(a[a.index("-j") + 1]) if "-j" in a else 28   # lst runs at once on the box (32 cores), one ssh job: value7_gen races 4 seeds, so j // 4 tables
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 200
    board = json.load(open(a[a.index("--board") + 1] if "--board" in a else os.path.join(L, "board.json")))
    os.makedirs(WD, exist_ok=True)
    have = {f[:-5] for f in os.listdir(WD) if f.endswith(".json") and not f.endswith(".cole.json")}
    ts = todo(board, verdicts(), have)[:mx]
    q2 = by_verdict(board, have, ("nowit11q", "nowit")); slow = [] if ts else q2[:SLOW_MAX]
    rt = [] if ts else retries(board, have)[:max(0, SLOW_MAX - len(slow))]
    up = os.path.exists(os.path.join(L, "box.up")) and time.time() - os.path.getmtime(os.path.join(L, "box.up")) < 180
    log("%d fresh tables, %d slow, %d to retry, tier2 left %d, box %s" % (len(ts), len(slow), len(rt), len(q2) - len(slow), "up" if up else "down"))
    if not (ts or slow or rt) or not up: return
    subprocess.run([os.path.join(HERE, "rrun.sh"), "--sync"], capture_output=True)
    from collections import Counter
    for name, batch_ts, par, env, miss in (("quick", ts, j, "LST_TOP_SEEDS=1 LST_TOP_S=8", "nowit11q"),
                                           ("slow", slow, max(1, j // 4), "LST_TOP_SEEDS=4 LST_TOP_S=30", "nowit11"),
                                           ("retry", rt, max(1, j // 4), "LST_TOP_SEEDS=4 LST_TOP_S=90", "nowit11b")):
        if not batch_ts: continue
        t0 = time.time()
        with tempfile.TemporaryDirectory(prefix="v7w.") as d:
            rc = batch(batch_ts, d, par, env)
            if rc == 76: log("box unreachable"); return
            if rc != 0: log("batch rc=%d: no verdicts written" % rc); return
            res = [judge(T, vm, os.path.join(d, "%d.json" % T), miss) for T, vm in batch_ts]
        log("%s witnesses in %.0f s: %s" % (name, time.time() - t0, dict(Counter(res))))

if __name__ == "__main__":
    main(sys.argv[1:])
