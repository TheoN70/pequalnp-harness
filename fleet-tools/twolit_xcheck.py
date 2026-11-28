# Cross-check of autosolve.twolit_live against circsat (AND/OR/NOT) on random two-lit tables: min size and none at size-1.
# usage: sat-venv/bin/python twolit_xcheck.py <seed> <trials> [n]
import random, sys
sys.path.insert(0, "."); import circsat, autosolve
random.seed(int(sys.argv[1])); trials = int(sys.argv[2]); n = int(sys.argv[3]) if len(sys.argv) > 3 else 4; bad = 0
for t in range(trials):
    M = sum(random.getrandbits(1) << (n * i + j) for i in range(n) for j in range(i, n))
    rows = [(1 << i) | (1 << j) for i in range(n) for j in range(i, n)]
    table = sum(1 << ((1 << i) | (1 << j)) for i in range(n) for j in range(i, n) if M >> (n * i + j) & 1)
    C = next(s for s in range(0, 20) if circsat.solve(n, s, table, rows, False) is not None)
    r = autosolve.twolit_live(n, M, max(C, 1), 600)
    L = 0 if C == 0 else (len(r["gates"]) if r else r)
    ok = L == C and (C <= 1 or autosolve.twolit_live(n, M, C - 1, 600) is False); bad += not ok
    print(t, hex(M), "livetl", L, "circsat", C, "" if ok else "MISMATCH", flush=True)
print("mismatches", bad, "of", trials)
