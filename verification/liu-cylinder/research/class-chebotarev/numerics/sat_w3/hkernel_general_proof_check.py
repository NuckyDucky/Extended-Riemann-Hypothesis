"""Check of the general-n proof of lemma (ii): for upper-triangular N, the map K(N) = {W : W^T = W N} -> upper
triangle (incl. diagonal) is injective, hence dim K(N) <= n(n+1)/2 for every n and field (triangularize over the
algebraic closure; dim K is a similarity invariant).  Over F_p, p in {2,3}, random upper-triangular N, n <= 12."""
import numpy as np, sys
def nullspace_mod(A, p):
    A = A.copy() % p; m, n = A.shape; piv = []; r = 0
    for c in range(n):
        rows = [i for i in range(r, m) if A[i, c] % p]
        if not rows: continue
        A[[r, rows[0]]] = A[[rows[0], r]]
        A[r] = (A[r] * pow(int(A[r, c]), -1, p)) % p
        for i in range(m):
            if i != r and A[i, c]: A[i] = (A[i] - A[i, c] * A[r]) % p
        piv.append(c); r += 1
        if r == m: break
    free = [c for c in range(n) if c not in piv]; basis = []
    for f in free:
        v = np.zeros(n, dtype=np.int64); v[f] = 1
        for i, c in enumerate(piv): v[c] = (-A[i, f]) % p
        basis.append(v)
    return np.array(basis, dtype=np.int64).reshape(len(basis), n)
def rank_mod(A, p):
    return A.shape[1] - nullspace_mod(A, p).shape[0] if A.size else 0
rng = np.random.default_rng(3); bad = 0; worst = {}
for p in (2, 3):
    for n in range(1, 13):
        for trial in range(30 if n > 8 else 60):
            N = np.triu(rng.integers(0, p, (n, n)))
            if trial == 0: N = np.eye(n, dtype=np.int64)
            # equations: W^T - W N = 0 as linear map on vec(W) (row-major)
            M = np.zeros((n * n, n * n), dtype=np.int64)
            for i in range(n):
                for j in range(n):
                    row = i * n + j
                    M[row, j * n + i] += 1                       # (W^T)_{ij} = W_{ji}
                    for k in range(n): M[row, i * n + k] -= N[k, j]   # (W N)_{ij}
            K = nullspace_mod(M, p)                               # basis of K(N)
            up = [i * n + j for i in range(n) for j in range(i, n)]
            proj = K[:, up] if K.size else np.zeros((0, len(up)), dtype=np.int64)
            inj = rank_mod(proj.T.copy(), p) == K.shape[0] if K.shape[0] else True
            if not inj or K.shape[0] > n * (n + 1) // 2: bad += 1
            worst[(p, n)] = max(worst.get((p, n), 0), K.shape[0])
print("injective onto upper triangle in every trial, dim <= n(n+1)/2:", bad == 0)
print("max dim seen (p, n): " + ", ".join(f"{k}:{v}" for k, v in sorted(worst.items()) if k[1] in (4, 8, 12)))
