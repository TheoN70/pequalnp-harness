#!/usr/bin/env python3
# lease_latency.py [--since 'YYYY-MM-DD HH:MM'] [--fam value6] : first sight -> LEASED latency (Orchestrator 2026-12-02, to compare with Scout's
# "PR before our first line, median -91 s"). First sight = the first line of an id in master/leases/board/board.hist (board_loop appends
# "<utc ISO> <id> <family> <points>" when board_watch first offers it); LEASED = its first dated LEASED line (evlog.sh). Read-only.
# Prints per family: n offered, n leased, median / p90 seconds. --demo: self-check.
import os, re, subprocess, sys, statistics, datetime as dt
T = os.path.dirname(os.path.abspath(__file__)); P = os.path.dirname(T)

def iso(s): return dt.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ")

def latencies(hist, leased, fam=None):   # hist: lines "<iso> <id> <fam> <pts>"; leased: {id: datetime}
    first = {}
    for l in hist:
        f = l.split()
        if len(f) >= 3 and f[1] not in first and (fam is None or f[2] == fam): first[f[1]] = (iso(f[0]), f[2])
    out = {}
    for i, (t, fm) in first.items():
        out.setdefault(fm, []).append((i, (leased[i] - t).total_seconds() if i in leased and leased[i] >= t else None))
    return out

def report(out):
    for fm, rows in sorted(out.items()):
        v = sorted(x for _, x in rows if x is not None)
        q = lambda p: v[min(len(v) - 1, int(p * len(v)))] if v else None
        print("%-12s offered %4d leased %4d  median %s s  p90 %s s" % (fm, len(rows), len(v), "-" if not v else round(statistics.median(v)), "-" if not v else round(q(0.9))))

if "--demo" in sys.argv:
    h = ["2026-12-02T10:00:00Z L-meta-1 value6 100", "2026-12-02T10:00:30Z L-meta-1 value6 100", "2026-12-02T10:01:00Z L-meta-2 value6 100", "2026-12-02T10:02:00Z L-meta-3 hull 30"]
    l = {"L-meta-1": iso("2026-12-02T10:00:20Z"), "L-meta-2": iso("2026-12-02T10:03:00Z")}
    o = latencies(h, l)
    assert o["value6"] == [("L-meta-1", 20.0), ("L-meta-2", 120.0)] and o["hull"] == [("L-meta-3", None)], o
    print("lease_latency demo ok"); sys.exit(0)
since = sys.argv[sys.argv.index("--since") + 1] if "--since" in sys.argv else None
fam = sys.argv[sys.argv.index("--fam") + 1] if "--fam" in sys.argv else None
ev = subprocess.run(["bash", os.path.join(T, "evlog.sh")] + (["--since", since] if since else []), capture_output=True, text=True).stdout
leased = {}
for l in ev.splitlines():
    m = re.match(r"(\d{4}-\d\d-\d\d) (\d\d:\d\d:\d\d) LEASED \S+ (L-[a-z]+-\d+)", l)
    if m and m[3] not in leased: leased[m[3]] = dt.datetime.strptime(m[1] + " " + m[2], "%Y-%m-%d %H:%M:%S")
hist = [l for l in open(os.path.join(P, "master/leases/board/board.hist")) if not since or l[:16].replace("T", " ") >= since]
report(latencies(hist, leased, fam))
