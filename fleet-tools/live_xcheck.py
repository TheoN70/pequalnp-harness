# Cross-check of fleet-tools/live modes 1 and 2 (6-input tables) on random functions of n inputs:
# mode 2 (AND, OR, NOT each a gate) against circsat; mode 1 (NOT free) must give F and ~F the same size, and <= mode 2.
# usage: sat-venv/bin/python live_xcheck.py <seed> <trials> [n] [live binary]
import random, re, subprocess, sys
sys.path.insert(0, "."); import circsat
random.seed(int(sys.argv[1])); trials = int(sys.argv[2]); n = int(sys.argv[3]) if len(sys.argv) > 3 else 4
exe = sys.argv[4] if len(sys.argv) > 4 else "./live"; bad = 0
def live(t, mode):
    t64 = sum(1 << r for r in range(64) if t >> (r % 2 ** n) & 1)
    o = subprocess.run([exe, "%016x" % t64, hex(2 ** n - 1), str(mode), "0", "0", "14", "22"], capture_output=True, text=True).stdout
    m = re.search(r"N=(\d+) FOUND", o); return int(m.group(1)) if m else None
for t in range(trials):
    f = random.getrandbits(2 ** n)
    if f in (0, 2 ** 2 ** n - 1): continue
    if any(all((f >> r & 1) == (f >> (r ^ 1 << i) & 1) for r in range(2 ** n)) for i in range(n)): continue   # live counts only circuits reading every input
    c = next(s for s in range(0, 20) if circsat.solve(n, s, f, None, False) is not None)
    m2, m1, m1n = live(f, 2), live(f, 1), live(f ^ (2 ** 2 ** n - 1), 1)
    ok = (m2 == c or (c == 0)) and m1 == m1n and (m1 or 0) <= (m2 or 0); bad += not ok
    print(t, hex(f), "circsat", c, "live2", m2, "live1", m1, "live1(~f)", m1n, "" if ok else "MISMATCH", flush=True)
print("mismatches", bad, "of", trials)
