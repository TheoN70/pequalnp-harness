#!/usr/bin/env python3
"""sixval_cache.py: k cache for the 6x6 AND/OR value titles above the desk's value_max gate (Orchestrator 2026-12-01).
board_watch offers a 6x6 title to sixval_gen (k 11..14, odinfree's #134376 engine) when value_max <= SIXVAL_KMAX (14);
a larger value_max may still hide k <= 14. This measures the whole grid on the box, in the background (RRUN_BG=1:
box_auto's idle clock is not held): liverep exact up to 14 gates (`none` = k > 14), else lsr for 11..14 (the least size
it finds: an upper bound, enough to offer: sixval_gen settles k itself). Offerable titles first, newest id first.

usage: python3 -I sixval_cache.py [--max N] [-j J]     (local: picks titles, runs the box job, appends master/leases/sixval_k.tsv)
       python3 -I sixval_cache.py --measure T,..        (on the box: one line "6:T k|none|timeout" per table)
       --demo
sixval_k.tsv: `6:T k|none|timeout <utc>`, last line per table wins (k may be 15 / 16 from lsr: an upper bound, not offered;
`none` = no circuit of <= 14 exactly and none of <= 16 by lsr); --redo-none measures earlier `none` lines again; board_watch reads it beside value_rep_k.tsv.
Box down: nothing runs (the measure is box-only: up to 14 x 120 s of liverep per table).
"""
import json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
L = os.environ.get("SIXVAL_LEASES") or os.path.join(HERE, "..", "master", "leases")
TSV = os.path.join(L, "sixval_k.tsv")
TITLE = re.compile(r"^Six-by-six table (\d+) on one active row and one active column needs exactly VALUE AND/OR gates")
KMAX = int(os.environ.get("SIXVAL_KMAX", "14"))
REDO = "--redo-none" in sys.argv   # measure the old `none` lines again (before lsr 15 / 16 was tried)

def measure(T):
    import autosolve
    c = autosolve.liverep(6, 6, T, KMAX, int(os.environ.get("SIXVAL_CACHE_LIVE_S", "120")))
    if c: return str(len(c["gates"]))
    if c is False:   # exact: no AND/OR circuit of <= KMAX gates; lsr at 15, 16 sizes odinfree's second engine (Orchestrator 2026-12-01)
        for k in (15, 16):
            c = autosolve.lsr(6, 6, T, k, int(os.environ.get("SIXVAL_CACHE_LSR_S", "40")))
            if c: return str(len(c["gates"]))
        return "none"   # > 14 exactly, and no lsr circuit of <= 16
    for k in range(11, KMAX + 1):   # liverep time-out: lsr (local search, upper bound only)
        c = autosolve.lsr(6, 6, T, k, int(os.environ.get("SIXVAL_CACHE_LSR_S", "40")))
        if c: return str(len(c["gates"]))
    return "timeout"

def known():
    last = {}
    for p in (TSV, os.path.join(L, "value_rep_k.tsv")):
        try:
            for l in open(p):
                t = l.split()
                if len(t) >= 2 and t[0].startswith("6:") and t[1] != "timeout": last.setdefault(p, {})[t[0]] = t[1]
        except OSError: pass
    return last.get(TSV, {}), last.get(os.path.join(L, "value_rep_k.tsv"), {})

def todo(board, nmax):
    mine, rv = known(); out = []
    for g in board.get("gaps") or []:
        m = TITLE.match(g.get("title") or "")
        if not m: continue
        key = "6:" + m[1]; vm = g.get("value_max")
        if (key in mine and not (REDO and mine[key] == "none")) or (rv.get(key, "").isdigit() and int(rv[key]) <= 10) or (type(vm) is int and vm <= KMAX): continue
        nid = int((re.search(r"(\d+)$", g.get("id") or "") or [0, 0])[1])
        out.append((g.get("offerable") is not True, -nid, int(m[1])))
    seen, res = set(), []
    for _, _, T in sorted(out):
        if T not in seen: seen.add(T); res.append(T)
    return res[:nmax]

def main(a):
    if a[:1] == ["--measure"]:
        import multiprocessing as mp
        ts = [int(x) for x in a[1].split(",") if x]
        with mp.Pool(int(os.environ.get("SIXVAL_CACHE_J", "12"))) as p:
            for T, k in zip(ts, p.map(measure, ts, chunksize=1)): print("6:%d %s" % (T, k), flush=True)
        return
    nmax = int(a[a.index("--max") + 1]) if "--max" in a else 24
    j = a[a.index("-j") + 1] if "-j" in a else "12"
    up = os.path.join(L, "box.up")
    if not (os.path.exists(up) and time.time() - os.path.getmtime(up) < 180): print("box down: no run"); return
    try: board = json.load(open(os.path.join(L, "board.json")))
    except (OSError, ValueError): print("no board.json"); return
    ts = todo(board, nmax)
    if not ts: print("nothing to measure"); return
    r = subprocess.run([os.path.join(HERE, "rrun.sh"), "-m", "40G", "-t", "60m", "--", "env", "SIXVAL_CACHE_J=" + j, "LSR_PAR=1",
                        "python3", "-I", os.path.join(HERE, "sixval_cache.py"), "--measure", ",".join(map(str, ts))],
                       capture_output=True, text=True, env={**os.environ, "RRUN_BG": "1"})
    stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()); n = 0
    with open(TSV, "a") as f:
        for l in r.stdout.splitlines():
            t = l.split()
            if len(t) == 2 and t[0].startswith("6:"): f.write("%s %s %s\n" % (t[0], t[1], stamp)); n += 1
    print("measured %d of %d tables (rrun rc %d)" % (n, len(ts), r.returncode))

def demo():
    import tempfile
    global L, TSV
    with tempfile.TemporaryDirectory() as d:
        L, TSV = d, os.path.join(d, "sixval_k.tsv")
        open(os.path.join(d, "value_rep_k.tsv"), "w").write("6:5 9 x\n6:6 big x\n")
        open(TSV, "w").write("6:7 13 x\n")
        T = lambda t, i, vm, off=True: {"id": "L-meta-%d" % i, "title": "Six-by-six table %d on one active row and one active column needs exactly VALUE AND/OR gates of fan-in at most two" % t, "value_max": vm, "offerable": off}
        b = {"gaps": [T(5, 1, 18), T(6, 2, 18), T(7, 3, 18), T(8, 4, 12), T(9, 5, 19), T(10, 6, 20, False), T(11, 7, 20)]}
        assert todo(b, 9) == [11, 9, 6, 10], todo(b, 9)   # 5: rep_value_gen's; 7: known; 8: value_max <= 14; offerable newest first
    print("sixval_cache demo ok")

if __name__ == "__main__":
    demo() if sys.argv[1:] == ["--demo"] else main(sys.argv[1:])
