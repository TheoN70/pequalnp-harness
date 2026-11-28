# Cross-check of autosolve.liverep against circsat --no-not on random 3x4 one-a-side matrices: sizes, and none at size-1.
# usage: sat-venv/bin/python liverep_xcheck.py <seed> <trials>   (Harness4 2026-11-28: seeds 1 and 7, 70 matrices, 0 real disagreements)
import random, sys
sys.path.insert(0, "."); import circsat, autosolve
random.seed(int(sys.argv[1])); n, m, trials = 3, 4, int(sys.argv[2]); bad = 0
for t in range(trials):
    M = random.getrandbits(n * m) or 1
    rows = [(1 << u) | (1 << (n + v)) for u in range(n) for v in range(m)]
    table = sum(1 << ((1 << u) | (1 << (n + v))) for u in range(n) for v in range(m) if M >> (m * u + v) & 1)
    C = next(s for s in range(0, 15) if circsat.solve(n + m, s, table, rows, True) is not None)
    L = next((s for s in range(0, 15) if autosolve.liverep(n, m, M, s, 60)), None) if C else 0
    ok = L == C and (C <= 1 or autosolve.liverep(n, m, M, C - 1, 60) is False); bad += not ok
    print(t, hex(M), "liverep", L, "circsat", C, "" if ok else "MISMATCH", flush=True)
print("mismatches", bad, "of", trials)
