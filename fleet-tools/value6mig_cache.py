#!/usr/bin/env python3
"""value6mig_cache.py: pre-build, on the remote box, the six-input value files (k 9..13) of non-monotone tables, so that a lease
only copies a checked file (Orchestrator 2026-12-02; owner ~18:00 UTC: a pre-built stock, as foudress does).

Tables, in this order, newest id first in each tier, not judged yet in master/leases/value6mig.tsv and not monotone / cheap
(value6_cache ok / sol): (1) offerable board tables, (2) the board's other ones (at_cap, resting, paused), both of value_max in
MIG_VMAX (11..14), (3) titles of master/leases/reserve/titles.tsv not on the board whose unit desk/step says `open` (probed in the
background of a pass, one per MIG_PROBE_S 10 s, at most MIG_PROBE_N a pass (default 0, off: 63 probes found 0 open on 2026-12-02), newest first, under reserve.py's probe gate;
results in master/leases/value6mig_probe.tsv, re-probed after 24 h unless not_open).
Two engines, each on the box (rrun --here, RRUN_BG=1, MIG_GEN_T 40m): value6nm_gen.py (Sol, V_meta_76702; k <= 11: exit 4 above,
3 monotone / k < 9) and miguel_gen.py (MiguelTorresPerez #141853; k = free-NOT size + 2, exit 3 otherwise). Sol first when
value6_cache says nm or value_max <= 11, else Miguel first; the other one when the first gives no file. Then rcompile.sh -m 16G there; kept when it
compiles with no error and is <= MIG_MAX_BYTES (500000): master/leases/value6mig/<T>.lean, written for the placeholder id
L-meta-1 (value6nm_gen.py puts the unit's id in at lease time). Verdict lines `<T> mig|big|fail <bytes> <peak_kb> <utc>`
in master/leases/value6mig.tsv (last line wins); board_watch offers `mig` tables. Box down: nothing.

usage: python3 -I value6mig_cache.py [--max N] [-j J]      |   --demo
"""
import json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.realpath(__file__)); PENP = os.path.dirname(os.path.dirname(HERE))
L = os.path.join(PENP, "master", "leases"); TSV = os.path.join(L, "value6mig.tsv"); KEEP = os.path.join(L, "value6mig")
WORK = os.path.join(PENP, "work", "value6mig")
TITLE = re.compile(r"^The six-input function with table (\d+) has an AND/OR/NOT circuit of fan-in two with at most")
MAXB = int(os.environ.get("MIG_MAX_BYTES", "500000"))
PID = "L-meta-1"   # placeholder id of a kept file (its module V_meta_1__k<k>)
VMAX = [int(x) for x in os.environ.get("MIG_VMAX", "11,12,13,14").split(",")]
PROBE = os.path.join(L, "value6mig_probe.tsv"); TITLES = os.path.join(L, "reserve", "titles.tsv")

def mono(T): return all(not (T >> x & 1) or T >> (x | 1 << i) & 1 for x in range(64) for i in range(6))

def last(path, col=1):
    d = {}
    try:
        for l in open(path):
            t = l.split()
            if len(t) > col: d[t[0]] = t[1:]
    except OSError: pass
    return d

def num(gid): n = re.search(r"(\d+)$", gid or ""); return int(n[1]) if n else 0

def board():
    try: return json.load(open(os.path.join(L, "board.json"))).get("gaps", [])
    except (OSError, ValueError, AttributeError): return []

def tables(hint=None):
    """the tables still to build, in tier order (see the header); hint[T] = value_max (None for a titles.tsv table)"""
    k = last(os.path.join(L, "value6_k.tsv")); done = last(TSV); order = []; onb = set()
    for x in board():
        m = TITLE.match(x.get("title", "")); onb.add(x.get("id"))
        if not m or x.get("value_max") not in VMAX or m[1] in done or k.get(m[1], ["-"])[0] in ("ok", "sol") or mono(int(m[1])): continue
        order.append((0 if x.get("offerable") else 1, -num(x.get("id")), m[1]))
        if hint is not None: hint[m[1]] = x["value_max"]
    for gid, st in last(PROBE).items():
        m = TITLE.match(titles().get(gid, ""))
        if st[0] != "open" or gid in onb or not m or m[1] in done or k.get(m[1], ["-"])[0] in ("ok", "sol") or mono(int(m[1])): continue
        order.append((2, -num(gid), m[1]))
    seen, out = set(), []
    for _, _, t in sorted(order):
        if t not in seen: seen.add(t); out.append(t)
    return out

def titles():
    d = {}
    try:
        for l in open(TITLES, encoding="utf-8"):
            t = l.rstrip("\n").split("\t")
            if len(t) > 1: d[t[0]] = t[1]
    except OSError: pass
    return d

def to_probe():
    """titles.tsv ids of non-monotone six-input value units not on the board, never probed, or probed > 24 h ago and not not_open; newest first"""
    onb = {x.get("id") for x in board()}; seen = {}
    try:
        for l in open(PROBE):
            t = l.split()
            if len(t) >= 3: seen[t[0]] = (t[1], time.mktime(time.strptime(t[2], "%Y-%m-%dT%H:%M:%SZ")) - time.timezone)
    except (OSError, ValueError): pass
    out = []
    for gid, ti in titles().items():
        m = TITLE.match(ti)
        if not m or gid in onb or mono(int(m[1])): continue
        s = seen.get(gid)
        if s and (s[0] == "not_open" or time.time() - s[1] < 86400): continue
        out.append(gid)
    return sorted(out, key=lambda g: -num(g))

def prober(stop):
    """desk/step for to_probe() ids, one per MIG_PROBE_S, at most MIG_PROBE_N, under reserve.py's gate (burst, pause, 429)"""
    sys.path.insert(0, HERE); import reserve as R
    for gid in to_probe()[:int(os.environ.get("MIG_PROBE_N", "0"))]:
        if stop.is_set() or not R.probe_gate()[0]: return
        code, d = R.step_code(gid)
        if code == "429": open(os.path.join(L, "reserve", "probe.429"), "w").write(str(time.time())); return
        if code == "200" and d and d.get("state"):
            with open(PROBE, "a") as f: f.write("%s %s %s\n" % (gid, d["state"], time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        if stop.wait(float(os.environ.get("MIG_PROBE_S", "10"))): return

def box_up():
    up = os.path.join(L, "box.up")
    return os.path.exists(up) and time.time() - os.path.getmtime(up) < 180

def record(T, verdict, b, peak):
    with open(TSV, "a") as f: f.write("%s %s %s %s %s\n" % (T, verdict, b, peak, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))

def gen(T, eng, w, out, env):
    """one engine on the box: its exit code (76 = box down) and output"""
    try: os.remove(os.path.join(w, out))
    except OSError: pass
    cmd = (["env", "VALUE6NM_KMAX=11", os.path.join(HERE, "sat-venv", "bin", "python"), "-I", os.path.join(HERE, "value6nm_gen.py")] if eng == "sol" else
           ["env", "MG_MAXSTATES=" + os.environ.get("MIG_MAXSTATES", "3500"), "python3", "-I", os.path.join(HERE, "miguel_gen.py")])
    r = subprocess.run([os.path.join(HERE, "rrun.sh"), "--here", "-m", "4G", "-t", os.environ.get("MIG_GEN_T", "40m"), "--"] + cmd +
                       ["--table", T, "--id", PID, out], cwd=w, env=env, capture_output=True, text=True)
    return r.returncode, (r.stderr or r.stdout).strip()[-120:]

def one(T, vmax=None):
    w = os.path.join(WORK, T); os.makedirs(w, exist_ok=True)
    out = "mig.lean"; env = dict(os.environ, RRUN_BG="1"); f = os.path.join(w, out)
    sol_first = last(os.path.join(L, "value6_k.tsv")).get(T, ["-"])[0] == "nm" or (vmax or 99) <= 11
    rcs = []
    for eng in (["sol", "mig"] if sol_first else ["mig", "sol"]):
        rc, msg = gen(T, eng, w, out, env)
        if rc in (76, 255): return "box down"   # 255: ssh dropped mid-job (box stopped under it)
        rcs.append("%s%d" % (eng, 4 if eng == "sol" and (rc == 2 and "no circuit <=" in msg or "timed out" in msg) else rc))   # Sol: k > 12 (or live past 300 s): not its k
        if rc == 0 and os.path.exists(f): break
    else:
        bad = [x for x in rcs if not x.endswith(("3", "4"))]   # rc 3 / 4: not this engine's k; anything else: a real failure
        if bad: record(T, "fail", "-", "gen-" + "-".join(rcs)); return "gen %s %s" % ("/".join(rcs), msg)
        record(T, "no", "-", "-".join(rcs)); return "no engine (%s)" % "/".join(rcs)
    b = os.path.getsize(f)
    if b > MAXB: record(T, "big", b, "-"); return "too big %d" % b
    c = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", "16G", "-p", "1", "-t", "30m", f], env=env, capture_output=True, text=True)
    m = re.search(r" rc=(\d+) peak_kb=(\d+) errors=(\d+)", c.stdout)
    if c.returncode == 76 or not m: return "box down (compile)"
    if m[1] != "0" or m[3] != "0": record(T, "fail", b, "rc%s/err%s" % (m[1], m[3])); return "compile rc %s errors %s" % (m[1], m[3])
    os.makedirs(KEEP, exist_ok=True); tmp = os.path.join(KEEP, ".%s.tmp" % T)
    shutil.copy(f, tmp); os.replace(tmp, os.path.join(KEEP, "%s.lean" % T))
    record(T, "mig", b, m[2]); return "mig %s %d bytes %s KB" % (rcs[-1][:3], b, m[2])

def main(a):
    if "--count" in a: return count()
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 6
    j = int(a[a.index("-j") + 1]) if "-j" in a else int(os.environ.get("MIG_J", "3"))   # Master: -j in his loop, or MIG_J (fleet.env) without -j
    if not box_up(): print("box down: nothing", file=sys.stderr); return
    import fcntl
    lk = open(os.path.join(L, "value6mig.lock"), "w")
    try: fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError: print("another value6mig_cache run holds the lock", file=sys.stderr); return
    # each job takes the next table from the newest board.json when it starts (Orchestrator 2026-12-02: the race is minutes; a pass
    # over a list fixed at its start finished old tables while new ones waited); stops after mx tables or MIG_PASS_S (3600) seconds: at 600 s, 9 of 12 workers sat idle behind 40-min Miguel runs
    import threading
    busy, n, t0, mu, hint = set(), [0], time.time(), threading.Lock(), {}
    stop = threading.Event(); pr = threading.Thread(target=prober, args=(stop,)); pr.start()
    def worker():
        while True:
            with mu:
                if n[0] >= mx or time.time() - t0 > int(os.environ.get("MIG_PASS_S", "3600")): return
                T = next((t for t in tables(hint) if t not in busy), None)
                if T is None: return
                busy.add(T); n[0] += 1
            res = one(T, hint.get(T))
            print(T, res, flush=True)
            if res.startswith("box down"): return
    ths = [threading.Thread(target=worker) for _ in range(j)]
    for t in ths: t.start()
    for t in ths: t.join()
    stop.set(); pr.join()

def count():
    """board tables (non-monotone, value_max in MIG_VMAX) with a kept file, by k; and the rest by verdict"""
    import collections
    done = last(TSV); c = collections.Counter(); tot = set()
    for x in board():
        m = TITLE.match(x.get("title", ""))
        if not m or x.get("value_max") not in VMAX or mono(int(m[1])) or m[1] in tot: continue
        tot.add(m[1]); f = os.path.join(KEEP, "%s.lean" % m[1])
        if os.path.exists(f):
            k = re.search(r"V_meta_1__k(\d+)\b", open(f, encoding="utf-8").read()); c["kept k=%s" % (k[1] if k else "?")] += 1
        else: c[done.get(m[1], ["todo"])[0]] += 1
    print("%d board tables:" % len(tot), ", ".join("%s %d" % kv for kv in sorted(c.items())))

def demo():
    import tempfile
    global TSV
    with tempfile.TemporaryDirectory() as d:
        TSV = os.path.join(d, "t.tsv"); record("5", "big", 600000, "-"); record("5", "mig", 400000, 4000000)
        assert last(TSV)["5"][:2] == ["mig", "400000"]
    assert mono(0xffff0000ffff0000) and not mono(0x00000000ffff0000 ^ 1)
    print("value6mig_cache demo ok")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
