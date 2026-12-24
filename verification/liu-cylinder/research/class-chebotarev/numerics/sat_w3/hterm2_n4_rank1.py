"""Exhaustive structured test of the two-H conjecture at n = 4 over F2:
M1 = I, N1 over all similarity-class representatives (rational canonical forms), M2 = u v^T, N2 = x y^T rank one
(all nonzero u, v, x, y).  Bound n(n+1)/2 = 10."""
import itertools, numpy as np
from hterm2_small import kdims
n = 4
def all_mats(n):
    N = 1 << (n * n)
    return ((np.arange(N)[:, None] >> np.arange(n * n)[None, :]) & 1).reshape(N, n, n).astype(np.int64)
def det2(m):
    m = m.copy() % 2; r = 0
    for c in range(n):
        p = [i for i in range(r, n) if m[i, c]]
        if not p: return 0
        m[[r, p[0]]] = m[[p[0], r]]
        for i in range(n):
            if i != r and m[i, c]: m[i] ^= m[r]
        r += 1
    return 1
def inv2(g):
    a = np.concatenate([g % 2, np.eye(n, dtype=np.int64)], axis=1)
    for c in range(n):
        p = next(i for i in range(c, n) if a[i, c]); a[[c, p]] = a[[p, c]]
        for i in range(n):
            if i != c and a[i, c]: a[i] ^= a[c]
    return a[:, n:]
mats = all_mats(n)
GL = [g for g in mats if det2(g)]
seen, reps = set(), []
for m in mats:
    k = m.tobytes()
    if k in seen: continue
    reps.append(m)
    for g in GL: seen.add(((g @ m @ inv2(g)) % 2).tobytes())
print("GL4(F2) order", len(GL), "| similarity classes", len(reps))
vecs = [np.array(v, dtype=np.int64) for v in itertools.product((0, 1), repeat=n) if any(v)]
R1 = np.array([np.outer(a, b) for a in vecs for b in vecs])          # 225 rank-one matrices
I = np.eye(n, dtype=np.int64); worst = 0; cnt = 0
for N1 in reps:
    for i2 in range(len(R1)):
        Bn = len(R1)
        d = kdims(np.broadcast_to(I, (Bn, n, n)).copy(), np.broadcast_to(N1, (Bn, n, n)).copy(),
                  np.broadcast_to(R1[i2], (Bn, n, n)).copy(), R1)
        worst = max(worst, int(d.max())); cnt += Bn
print(f"n=4, M1=I, N1 over {len(reps)} classes, M2,N2 rank one: {cnt} cases, max dim {worst}, bound 10")
