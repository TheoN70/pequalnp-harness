#!/usr/bin/env python3
"""table2_m14.py: sort the Table 2 tables that board_watch.py marked "big" (live found no circuit <= 13 in its 4 s) into M = 14
and M >= 15, for the M = 14 route (dek_fit.py, Orchestrator 2026-11-30: keep >= 15 out).

usage: python3 -I table2_m14.py [--max N] [--seeds 8] [--secs 60]
For each table whose last line in master/leases/table2_m.tsv is "big": lst mode 0 with 14 gates, SEEDS seeds raced for SECS s
(one core each, cores from `slots`); a 14-gate AND/OR circuit = "14" (M <= 14; autosolve's exact live still sends an M = 13
table to sol13_gen), none = "15+" (never offered; an lst miss only keeps a unit out). Appends "<table> 14|15+ <utc>".
board_watch offers table2 for M in 5..14 (14 only from these lines). ~1-3 min per table.
"""
import os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(__file__))
TSV = os.path.join(HERE, "..", "master", "leases", "table2_m.tsv")
arg = lambda k, d: int(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else d

def witness14(T, seeds, secs):
    cores = subprocess.run([os.path.join(HERE, "slots"), str(seeds), "--list"], capture_output=True, text=True).stdout.split() or ["0"]
    ps = [subprocess.Popen(["taskset", "-c", cores[i % len(cores)], os.path.join(HERE, "lst"), "0", "14", str(i + 1), str(secs), "6", "0", str(T)],
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True) for i in range(seeds)]
    found = False
    for p in ps:
        o = p.communicate()[0]
        found = found or o.startswith("FOUND")
    return found

def main():
    last = {}
    for l in open(TSV):
        t = l.split()
        if len(t) >= 2: last[t[0]] = t[1]
    todo = [t for t, v in last.items() if v == "big"][:arg("--max", 1000)]
    for t in todo:
        t0 = time.time(); v = "14" if witness14(int(t), arg("--seeds", 8), arg("--secs", 60)) else "15+"
        with open(TSV, "a") as f: f.write("%s %s %s\n" % (t, v, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        print(t, v, "%.0fs" % (time.time() - t0), flush=True)

if __name__ == "__main__":
    main()
