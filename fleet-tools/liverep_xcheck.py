# Cross-check of autosolve.liverep against circsat --no-not on random 3x4 one-a-side matrices: sizes, and none at size-1.
# usage: sat-venv/bin/python liverep_xcheck.py <seed> <trials> [n m]   (Harness4 2026-11-28: seeds 1 and 7, 70 matrices, 0 real disagreements)
import random, sys
sys.path.insert(0, "."); import circsat, autosolve
random.seed(int(sys.argv[1])); trials = int(sys.argv[2]); n, m = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (3, 4); bad = 0
def dominate(M, t):   # every 2nd matrix: one row (t%4==1) or column (t%4==3) set to the AND of the others, so it may go unread
    A = [[M >> (m * u + v) & 1 for v in range(m)] for u in range(n)]
    if t % 4 == 1: A[0] = [min(A[u][v] for u in range(1, n)) for v in range(m)]
    if t % 4 == 3:
        for u in range(n): A[u][0] = min(A[u][1:])
    return sum(A[u][v] << (m * u + v) for u in range(n) for v in range(m)) or 1
for t in range(trials):
    M = dominate(random.getrandbits(n * m) or 1, t)
    rows = [(1 << u) | (1 << (n + v)) for u in range(n) for v in range(m)]
    table = sum(1 << ((1 << u) | (1 << (n + v))) for u in range(n) for v in range(m) if M >> (m * u + v) & 1)
    C = next(s for s in range(0, 15) if circsat.solve(n + m, s, table, rows, True) is not None)
    L = next((s for s in range(0, 15) if autosolve.liverep(n, m, M, s, 60)), None) if C else 0
    ok = L == C and (C <= 1 or autosolve.liverep(n, m, M, C - 1, 60) is False); bad += not ok
    print(t, hex(M), "liverep", L, "circsat", C, "" if ok else "MISMATCH", flush=True)
print("mismatches", bad, "of", trials)
