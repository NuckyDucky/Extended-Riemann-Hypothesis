"""Probe (lower bounds only) of kappa2 = max dim {V : V^T = M1 V M1' + M2 V M2'} over F2 (two H terms).
Random + structured search; any value found is a valid lower bound on kappa2 (an exclusion would need an upper bound)."""
import numpy as np, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hterm_kernel import rank2
n = 8
def dimK2(M1, P1, M2, P2):
    rows = []
    for a in range(n):
        for d in range(n):
            row = np.zeros(n * n, dtype=np.uint8)
            row[d * n + a] ^= 1
            for (M, P) in ((M1, P1), (M2, P2)):
                for b in range(n):
                    if M[a, b]:
                        for c in range(n):
                            if P[c, d]: row[b * n + c] ^= 1
            rows.append(row)
    return n * n - rank2(np.array(rows))
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
I = np.eye(n, dtype=np.uint8)
def lowrank(r): return ((rng.integers(0, 2, (n, r)) @ rng.integers(0, 2, (r, n))) % 2).astype(np.uint8)
best = (0, None)
def consider(tag, *Ms):
    global best
    v = dimK2(*Ms)
    if v > best[0]:
        best = (v, tag); print('new best', v, tag, flush=True)
consider('M1=M1p=I, M2=0', I, I, 0 * I, 0 * I)
for t in range(1500):
    kind = t % 5
    if kind == 0:
        consider('I,I + lowrank', I, I, lowrank(rng.integers(1, 5)), lowrank(rng.integers(1, 9)))
    elif kind == 1:
        consider('random full', rng.integers(0, 2, (n, n)).astype(np.uint8), rng.integers(0, 2, (n, n)).astype(np.uint8),
                 rng.integers(0, 2, (n, n)).astype(np.uint8), rng.integers(0, 2, (n, n)).astype(np.uint8))
    elif kind == 2:
        k = rng.integers(1, 8); Pu = np.zeros((n, n), dtype=np.uint8); Pu[:k, :k] = np.eye(k, dtype=np.uint8)
        Pw = (I - Pu) % 2
        consider('block projections + perturb', Pu, (Pu + lowrank(1) * (t % 2)) % 2, Pw, Pw)
    elif kind == 3:
        consider('I,I + I,lowrank', I, I, I, lowrank(rng.integers(1, 4)))
    else:
        A = lowrank(rng.integers(1, 9)); B = lowrank(rng.integers(1, 9))
        consider('lowrank pairs', A, B, lowrank(rng.integers(1, 9)), lowrank(rng.integers(1, 9)))
print('best found', best)
json.dump(dict(best=best[0], tag=best[1]), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'hterm2_probe.json'), 'w'))
