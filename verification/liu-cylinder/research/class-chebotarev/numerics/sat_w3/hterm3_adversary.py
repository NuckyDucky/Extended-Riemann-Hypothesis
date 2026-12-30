"""Same adversarial search as hterm2_adversary.py, with k H terms: V^T = sum_{i<k} M_i V N_i over F2."""
import sys, numpy as np
from hterm2_small import rank_batch
n, k, steps, restarts = (int(x) for x in sys.argv[1:5])
bound = n * (n + 1) // 2
def kd(Ms):          # Ms: list of 2k arrays (B, n, n)
    B = Ms[0].shape[0]
    K = sum(np.einsum('bij,bkl->bikjl', Ms[2*t], np.transpose(Ms[2*t+1], (0, 2, 1))) for t in range(k))
    K = K.reshape(B, n*n, n*n) % 2
    P = np.zeros((n*n, n*n), dtype=np.int64)
    for i in range(n):
        for j in range(n): P[i*n+j, j*n+i] = 1
    K = (K + P[None]) % 2
    w = (np.uint64(1) << np.arange(n*n, dtype=np.uint64))
    rows = (K.astype(np.uint64) * w[None, None, :]).sum(axis=2).astype(np.uint64)
    return n*n - rank_batch(rows, n*n)
rng = np.random.default_rng(5); best = 0
for r in range(restarts):
    M = [np.eye(n, dtype=np.int64) if (t < 2 and r % 2 == 0) else rng.integers(0, 2, (n, n)) for t in range(2*k)]
    if r % 2 == 0:
        for t in range(2, 2*k): M[t] = np.zeros((n, n), np.int64)
    cur = int(kd([m[None] for m in M])[0])
    for s in range(steps):
        Bn = 2 * k * n * n
        cand = [np.repeat(m[None], Bn, axis=0).copy() for m in M]
        for b in range(Bn):
            t, q = divmod(b, n*n); i, j = divmod(q, n); cand[t][b, i, j] ^= 1
        d = kd(cand); mx = d.max()
        if mx < cur - 1: break
        ch = np.flatnonzero(d == mx) if mx >= cur else np.flatnonzero(d >= cur - 1)
        b = rng.choice(ch); M = [c[b] for c in cand]; cur = int(d[b]); best = max(best, cur)
        if cur > bound:
            print(f"k={k} n={n}: EXCEEDS: dim {cur} > {bound}"); print([m.tolist() for m in M]); sys.exit(0)
print(f"k={k} n={n}: max dim {best}, bound {bound}")
