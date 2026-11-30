#!/usr/bin/env python3
"""value7_wit.py: witness-only pre-pass for the seven-input value family (Orchestrator 2026-11-30 08:3x: lst took ~1/3 of
each leased unit's time). For every OFFERABLE monotone 7-input table of the saved board, best points first, with no
witness yet (master/leases/value7/<T>.json) and no bad verdict in value7_k.tsv, value7_gen.py runs on the remote box
in ONE rrun.sh --here job per pass (xargs -P j, default 28) and its AND/OR witness is kept as master/leases/value7/<T>.json,
which autosolve's value7 branch passes to value7_gen (--witness): the same file, no lst at lease time. No compile and no
value7_k.tsv line (value7_cache.py keeps judging); a witness of k > VALUE7_KMAX (11) is not kept (it would skip
value7_gen's k guard): the table gets a `big` line instead, so board_watch never offers it unless value7_cache compiles it ok. Box down: nothing (local cores belong to the checks).
  python3 -I fleet-tools/value7_wit.py [-j 28] [--max 200] [--board FILE]        python3 -I fleet-tools/value7_wit.py --demo
"""
import json, os, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
from value7_gen import monotone, TITLE
L = os.path.join(HERE, "..", "master", "leases"); WD = os.path.join(L, "value7")
BAD = ("fail", "nomono", "nocole", "nowit11", "nowit11b", "big", "heavy", "gtmax")   # old "nowit" lines: measured once more (Harness4 2026-11-30)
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

def retries(board, have, now=None):   # "nowit11" tables older than RETRY_MIN, once, with the long budget
    now = now or time.time(); v = verdicts(True); out = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if not m or x.get("offerable") is not True: continue
        T = int(m[1]); st = v.get(str(T))
        if not st or st[0] != "nowit11" or str(T) in have: continue
        try: age = now - time.mktime(time.strptime(st[1], "%Y-%m-%dT%H:%M:%SZ")) + time.timezone
        except ValueError: continue
        if age >= RETRY_MIN * 60: out.append((-(x.get("points") or 0), T, x.get("value_max") if type(x.get("value_max")) is int else 16))
    return [(T, vm) for _, T, vm in sorted(out)]

def todo(board, v, have):
    out = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if not m or x.get("offerable") is not True: continue
        T = int(m[1])
        if str(T) in have or v.get(str(T)) in BAD or not monotone(T): continue
        out.append((-(x.get("points") or 0), T, x.get("value_max") if type(x.get("value_max")) is int else 16))
    seen, res = set(), []
    for _, T, vm in sorted(out):
        if T not in seen: seen.add(T); res.append((T, vm))
    return res

def judge(T, vm, wit, retry=False):
    """verdict for one witness file: kept as master/leases/value7/<T>.json, or a gtmax / big / nowit11 / nowit11b line"""
    if not os.path.exists(wit):   # lst found no AND/OR circuit <= 11: nowit11 (retried once after RETRY_MIN with LST_TOP_S 90),
        with open(os.path.join(L, "value7_k.tsv"), "a") as f:   # then nowit11b for good; board_watch offers neither
            f.write("%d %s - - - %s\n" % (T, "nowit11b" if retry else "nowit11", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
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
    if a == ["--demo"]:
        b = {"gaps": [{"title": "The 7-input function with table 340282365574059700407286202046028447744 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 102},
                      {"title": "The 7-input function with table 340282366920938363131533567160894881792 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 120},
                      {"title": "The 7-input function with table 3 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 172},
                      {"title": "The 7-input function with table 340282224389164615305844989632758939648 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": True, "points": 130},
                      {"title": "The 7-input function with table 340282366920920324872160086248258535424 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "offerable": False, "points": 200}]}
        r = todo(b, {"340282224389164615305844989632758939648": "fail"}, {"340282365574059700407286202046028447744"})
        assert r == [(340282366920938363131533567160894881792, 16)], r   # non-monotone, judged bad, witness kept, not offerable: skipped
        assert (340282366920938363131533567160894881792, 16) in todo(b, {"340282366920938363131533567160894881792": "nowit"}, set())   # old nowit: once more
        assert not [r for r in todo(b, {"340282366920938363131533567160894881792": "nowit11"}, set()) if r[0] == 340282366920938363131533567160894881792]
        global L
        with tempfile.TemporaryDirectory() as dd:
            L0, L = L, dd
            T2 = "340282366920938363131533567160894881792"
            open(os.path.join(dd, "value7_k.tsv"), "w").write("%s nowit11 - - - %s\n" % (T2, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 3600))))
            assert retries(b, set()) == [(int(T2), 16)]                                   # an hour old: retried
            open(os.path.join(dd, "value7_k.tsv"), "a").write("%s nowit11 - - - %s\n" % (T2, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
            assert retries(b, set()) == []                                                # fresh: not yet
            L = L0
        print("value7_wit demo ok"); return
    j = int(a[a.index("-j") + 1]) if "-j" in a else 28   # lst runs at once on the box (32 cores), one ssh job: value7_gen races 4 seeds, so j // 4 tables
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 200
    board = json.load(open(a[a.index("--board") + 1] if "--board" in a else os.path.join(L, "board.json")))
    os.makedirs(WD, exist_ok=True)
    have = {f[:-5] for f in os.listdir(WD) if f.endswith(".json") and not f.endswith(".cole.json")}
    ts = todo(board, verdicts(), have)[:mx]; rt = retries(board, have)[:max(0, mx - len(ts))]
    up = os.path.exists(os.path.join(L, "box.up")) and time.time() - os.path.getmtime(os.path.join(L, "box.up")) < 180
    log("%d tables without a witness, %d to retry, box %s" % (len(ts), len(rt), "up" if up else "down"))
    if not (ts or rt) or not up: return
    subprocess.run([os.path.join(HERE, "rrun.sh"), "--sync"], capture_output=True)
    from collections import Counter
    for batch_ts, retry in ((ts, False), (rt, True)):
        if not batch_ts: continue
        t0 = time.time()
        with tempfile.TemporaryDirectory(prefix="v7w.") as d:
            rc = batch(batch_ts, d, max(1, j // 4), "LST_TOP_S=90" if retry else "")
            if rc == 76: log("box unreachable"); return
            if rc != 0: log("batch rc=%d: no verdicts written" % rc); return
            res = [judge(T, vm, os.path.join(d, "%d.json" % T), retry) for T, vm in batch_ts]
        log("%s in %.0f s: %s" % ("retries" if retry else "witnesses", time.time() - t0, dict(Counter(res))))

if __name__ == "__main__":
    main(sys.argv[1:])
