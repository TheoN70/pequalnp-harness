#!/usr/bin/env python3
"""value6mig_cache.py: pre-build, on the remote box, the k = 13 six-input value files of miguel_gen.py (MiguelTorresPerez's
engine, #141853) for offerable non-monotone tables, so that a lease only copies a checked file (Orchestrator 2026-12-02).

Tables: value6_k.tsv lines `big 13` (value6_cache's k = free-NOT size + 2: a 4-point alternating chain and an lst witness),
offerable first (master/leases/board.json), newest id first; one not judged yet in master/leases/value6mig.tsv.
Each: miguel_gen.py on the box (rrun --here, RRUN_BG=1, MIG_GEN_T 40m), then rcompile.sh -m 16G there; kept when it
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
PID = "L-meta-1"; PSID = "V_meta_1__k13"   # placeholder id of a kept file

def last(path, col=1):
    d = {}
    try:
        for l in open(path):
            t = l.split()
            if len(t) > col: d[t[0]] = t[1:]
    except OSError: pass
    return d

def tables():
    k = last(os.path.join(L, "value6_k.tsv")); done = last(TSV)
    want = {t for t, v in k.items() if v[:2] == ["big", "13"] and t not in done}
    try: board = json.load(open(os.path.join(L, "board.json")))
    except (OSError, ValueError): board = {}
    order = []
    for x in board.get("gaps", []):
        m = TITLE.match(x.get("title", ""))
        if m and m[1] in want:
            n = re.search(r"(\d+)$", x.get("id", "")); order.append((not x.get("offerable"), -(int(n[1]) if n else 0), m[1]))
    seen, out = set(), []
    for _, _, t in sorted(order):
        if t not in seen: seen.add(t); out.append(t)
    return out

def box_up():
    up = os.path.join(L, "box.up")
    return os.path.exists(up) and time.time() - os.path.getmtime(up) < 180

def record(T, verdict, b, peak):
    with open(TSV, "a") as f: f.write("%s %s %s %s %s\n" % (T, verdict, b, peak, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))

def one(T):
    w = os.path.join(WORK, T); os.makedirs(w, exist_ok=True)
    out = "%s.lean" % PSID; env = dict(os.environ, RRUN_BG="1")
    r = subprocess.run([os.path.join(HERE, "rrun.sh"), "--here", "-m", "4G", "-t", os.environ.get("MIG_GEN_T", "40m"), "--",
                        "env", "MG_MAXSTATES=" + os.environ.get("MIG_MAXSTATES", "2000"), "python3", "-I", os.path.join(HERE, "miguel_gen.py"), "--table", T, "--id", PID, out], cwd=w, env=env, capture_output=True, text=True)
    if r.returncode == 76: return "box down"
    f = os.path.join(w, out)
    if r.returncode or not os.path.exists(f):
        record(T, "fail", "-", "gen-rc%d" % r.returncode); return "gen rc %d %s" % (r.returncode, (r.stderr or r.stdout).strip()[-120:])
    b = os.path.getsize(f)
    if b > MAXB: record(T, "big", b, "-"); return "too big %d" % b
    c = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", "16G", "-p", "1", "-t", "30m", f], env=env, capture_output=True, text=True)
    m = re.search(r" rc=(\d+) peak_kb=(\d+) errors=(\d+)", c.stdout)
    if c.returncode == 76 or not m: return "box down (compile)"
    if m[1] != "0" or m[3] != "0": record(T, "fail", b, "rc%s/err%s" % (m[1], m[3])); return "compile rc %s errors %s" % (m[1], m[3])
    os.makedirs(KEEP, exist_ok=True); tmp = os.path.join(KEEP, ".%s.tmp" % T)
    shutil.copy(f, tmp); os.replace(tmp, os.path.join(KEEP, "%s.lean" % T))
    record(T, "mig", b, m[2]); return "mig %d bytes %s KB" % (b, m[2])

def main(a):
    mx = int(a[a.index("--max") + 1]) if "--max" in a else 6; j = int(a[a.index("-j") + 1]) if "-j" in a else 3
    if not box_up(): print("box down: nothing", file=sys.stderr); return
    todo = tables()[:mx]
    print("%d tables to build" % len(todo), file=sys.stderr, flush=True)
    with ThreadPoolExecutor(j) as ex:
        for T, res in zip(todo, ex.map(one, todo)): print(T, res, flush=True)

def demo():
    import tempfile
    global TSV
    with tempfile.TemporaryDirectory() as d:
        TSV = os.path.join(d, "t.tsv"); record("5", "big", 600000, "-"); record("5", "mig", 400000, 4000000)
        assert last(TSV)["5"][:2] == ["mig", "400000"]
    print("value6mig_cache demo ok")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
