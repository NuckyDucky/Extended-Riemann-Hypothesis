"""Adversarial local search for a counterexample to the two-H kernel conjecture
dim{V : V^T = M1 V N1 + M2 V N2} <= n(n+1)/2 over F2.  Batch-evaluates every single-bit flip of the four matrices,
moves to a best neighbour (ties broken randomly, sideways moves allowed), restarts from optimal and random seeds."""
import sys, numpy as np
from hterm2_small import kdims
n = int(sys.argv[1]); steps = int(sys.argv[2]); restarts = int(sys.argv[3])
bound = n * (n + 1) // 2
rng = np.random.default_rng(11)
best_overall = 0
for r in range(restarts):
    if r % 3 == 0:   M = [np.eye(n, dtype=np.int64), np.eye(n, dtype=np.int64), np.zeros((n, n), np.int64), np.zeros((n, n), np.int64)]
    elif r % 3 == 1: M = [np.eye(n, dtype=np.int64), np.eye(n, dtype=np.int64), rng.integers(0, 2, (n, n)), rng.integers(0, 2, (n, n))]
    else:            M = [rng.integers(0, 2, (n, n)) for _ in range(4)]
    cur = int(kdims(*[m[None] for m in M])[0])
    for s in range(steps):
        B = 4 * n * n
        cand = [np.repeat(m[None], B, axis=0).copy() for m in M]
        for b in range(B):
            t, k = divmod(b, n * n); i, j = divmod(k, n)
            cand[t][b, i, j] ^= 1
        d = kdims(*cand)
        mx = d.max()
        if mx < cur - 1: break
        choices = np.flatnonzero(d == mx) if mx >= cur else np.flatnonzero(d >= cur - 1)
        b = rng.choice(choices)
        M = [c[b] for c in cand]; cur = int(d[b])
        best_overall = max(best_overall, cur)
        if cur > bound:
            print(f"COUNTEREXAMPLE n={n} dim={cur} > {bound}"); print([m.tolist() for m in M]); sys.exit(0)
print(f"n={n}: adversarial search ({restarts} restarts x {steps} steps) max dim = {best_overall}, bound = {bound}")
