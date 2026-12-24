"""Two-H-term kernel bound, small n, over F2.

K(M1,N1,M2,N2) = {V in F2^{n x n} : V^T = M1 V N1 + M2 V N2}.
Conjecture (needed at n = 8 to close 7 open w=3 classes): dim K <= n(n+1)/2.

Gauge: V = A W B gives M -> B^{-T} M A, N -> B N A^{-T} (both terms at once).
So WLOG M1 = I_r (+) 0.  With r = n the stabiliser is A = B^T, acting on N1 by
similarity, so N1 can be taken as a rational-canonical representative.

Modes:
  python hterm2_small.py exhaust2          all 2^16 tuples at n = 2
  python hterm2_small.py n3full            n = 3, M1 = I, N1 over class reps, M2, N2 free (2^18 each)
  python hterm2_small.py random n count    random tuples, also low-rank-biased ones
"""
import sys, itertools
import numpy as np

def rank_batch(rows, ncols):
    """rows: (B, R) uint64 bitmasks. Returns GF(2) rank per batch item."""
    rows = rows.copy()
    B, R = rows.shape
    rank = np.zeros(B, dtype=np.int64)
    used = np.zeros((B, R), dtype=bool)
    for c in range(ncols):
        bit = np.uint64(1) << np.uint64(c)
        has = ((rows & bit) != 0) & ~used
        anyp = has.any(axis=1)
        piv = np.argmax(has, axis=1)
        idx = np.nonzero(anyp)[0]
        if idx.size == 0:
            continue
        prow = rows[idx, piv[idx]]
        used[idx, piv[idx]] = True
        rank[idx] += 1
        sub = rows[idx]
        mask = ((sub & bit) != 0)
        mask[np.arange(idx.size), piv[idx]] = False
        sub ^= np.where(mask, prow[:, None], np.uint64(0))
        rows[idx] = sub
    return rank

def op_rows(M1, N1, M2, N2):
    """Batch of (B,n,n) 0/1 arrays -> (B, n*n) row bitmasks of V -> V^T + M1VN1 + M2VN2."""
    B, n, _ = M1.shape
    # vec row-major: vec(M V N) = kron(M, N^T) vec(V)
    K = (np.einsum('bij,bkl->bikjl', M1, np.transpose(N1, (0, 2, 1))) +
         np.einsum('bij,bkl->bikjl', M2, np.transpose(N2, (0, 2, 1))))
    K = K.reshape(B, n * n, n * n) % 2
    P = np.zeros((n * n, n * n), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            P[i * n + j, j * n + i] = 1
    K = (K + P[None]) % 2
    w = (np.uint64(1) << np.arange(n * n, dtype=np.uint64))
    return (K.astype(np.uint64) * w[None, None, :]).sum(axis=2).astype(np.uint64)

def kdims(M1, N1, M2, N2):
    n = M1.shape[1]
    return n * n - rank_batch(op_rows(M1, N1, M2, N2), n * n)

def all_mats(n):
    N = 1 << (n * n)
    b = ((np.arange(N)[:, None] >> np.arange(n * n)[None, :]) & 1)
    return b.reshape(N, n, n).astype(np.int64)

def report(tag, d, n, args=None):
    bound = n * (n + 1) // 2
    mx = int(d.max())
    print(f"{tag}: n={n} samples={d.size} max dim={mx} bound={bound} "
          f"{'EXCEEDS' if mx > bound else 'ok'}; hist={np.bincount(d).tolist()}")
    return mx > bound

def exhaust2():
    n = 2
    A = all_mats(2)  # 16
    worst = 0
    for i1, M1 in enumerate(A):
        idx = np.array(list(itertools.product(range(16), repeat=3)))
        B = idx.shape[0]
        d = kdims(np.broadcast_to(M1, (B, 2, 2)).copy(), A[idx[:, 0]], A[idx[:, 1]], A[idx[:, 2]])
        worst = max(worst, int(d.max()))
    print(f"exhaust2: all 65536 tuples, max dim = {worst}, bound = 3")

def classreps(n):
    """Similarity-class reps over F2 by brute force orbit sweep (n <= 3)."""
    mats = all_mats(n)
    keys = {tuple(m.ravel()) for m in mats}
    inv = [g for g in mats if round(abs(np.linalg.det(g))) % 2 == 1]
    reps, seen = [], set()
    for m in mats:
        k = tuple(m.ravel())
        if k in seen:
            continue
        reps.append(m)
        for g in inv:
            gi = np.round(np.linalg.inv(g) * np.linalg.det(g)).astype(np.int64) % 2  # adj = inv mod 2
            seen.add(tuple(((g @ m @ gi) % 2).ravel()))
    return reps

def n3full():
    n = 3
    A = all_mats(3)
    I = np.eye(3, dtype=np.int64)
    reps = classreps(3)
    print(f"n=3 similarity classes: {len(reps)}")
    worst, bad = 0, 0
    for N1 in reps:
        for j in range(0, 512, 32):
            i2 = np.repeat(np.arange(j, j + 32), 512)
            i3 = np.tile(np.arange(512), 32)
            B = i2.size
            d = kdims(np.broadcast_to(I, (B, 3, 3)).copy(), np.broadcast_to(N1, (B, 3, 3)).copy(),
                      A[i2], A[i3])
            worst = max(worst, int(d.max()))
            bad += int((d > 6).sum())
    print(f"n3full (M1 = I): max dim = {worst}, bound = 6, exceed count = {bad}")

def randomrun(n, count, seed=1):
    rng = np.random.default_rng(seed)
    out = []
    for mode in ("uniform", "lowrank"):
        if mode == "uniform":
            Ms = [rng.integers(0, 2, (count, n, n)) for _ in range(4)]
        else:
            Ms = []
            for _ in range(4):
                k = rng.integers(1, n + 1, count)
                U = rng.integers(0, 2, (count, n, n)); W = rng.integers(0, 2, (count, n, n))
                mask = (np.arange(n)[None, :] < k[:, None]).astype(np.int64)
                Ms.append((np.einsum('bik,bk,bkj->bij', U, mask, W)) % 2)
            Ms[0][: count // 4] = np.eye(n, dtype=np.int64)  # some with M1 = N1 = I
            Ms[1][: count // 4] = np.eye(n, dtype=np.int64)
        d = kdims(*Ms)
        out.append(report(f"random-{mode}", d, n))
    return any(out)

if __name__ == "__main__":
    m = sys.argv[1]
    if m == "exhaust2":
        exhaust2()
    elif m == "n3full":
        n3full()
    elif m == "random":
        randomrun(int(sys.argv[2]), int(sys.argv[3]))

def n3rank(r):
    """n = 3, M1 = I_r (+) 0, and (WLOG, by term swap and (M,N)->(N^T,M^T)) every other matrix of rank <= r."""
    n = 3
    A = all_mats(3)
    rk = np.array([np.linalg.matrix_rank(m) if True else 0 for m in A])
    # GF2 rank, not real rank
    rk = np.array([int(rank_batch(op_rows_dummy(m), 3)[0]) for m in A])
    S = A[rk <= r]
    M1 = np.zeros((3, 3), dtype=np.int64); M1[:r, :r] = np.eye(r, dtype=np.int64)
    worst, bad, tot = 0, 0, 0
    L = len(S)
    for a in range(L):
        i2 = np.repeat(np.arange(L), L); i3 = np.tile(np.arange(L), L)
        B = i2.size
        d = kdims(np.broadcast_to(M1, (B, 3, 3)).copy(), np.broadcast_to(S[a], (B, 3, 3)).copy(), S[i2], S[i3])
        worst = max(worst, int(d.max())); bad += int((d > 6).sum()); tot += B
    print(f"n3 rank-{r} (M1 = I_{r}+0, others rank <= {r}): tuples={tot} max dim={worst} bound=6 exceed={bad}")

def op_rows_dummy(m):
    w = (np.uint64(1) << np.arange(3, dtype=np.uint64))
    return (m.astype(np.uint64) * w[None, :]).sum(axis=1)[None, :].astype(np.uint64)

if __name__ == "__main__" and sys.argv[1] == "n3rank":
    n3rank(int(sys.argv[2]))

if __name__ == "__main__" and sys.argv[1] == "n8check":
    # lemma (iii) predicts dim K <= 48 (rank >= 16) for ANY two H terms at n = 8
    rng = np.random.default_rng(7)
    worst = 0
    for rep in range(10):
        Ms = []
        for _ in range(4):
            cnt = 4000
            k = rng.integers(1, 9, cnt)
            U = rng.integers(0, 2, (cnt, 8, 8)); W = rng.integers(0, 2, (cnt, 8, 8))
            mask = (np.arange(8)[None, :] < k[:, None]).astype(np.int64)
            Ms.append((np.einsum('bik,bk,bkj->bij', U, mask, W)) % 2)
        Ms[0][:1000] = np.eye(8, dtype=np.int64); Ms[1][:1000] = np.eye(8, dtype=np.int64)
        Ms[2][:500] = np.eye(8, dtype=np.int64); Ms[3][:500] = np.eye(8, dtype=np.int64)
        d = kdims(*Ms); worst = max(worst, int(d.max()))
    print(f"n8check: 40000 two-H tuples, max dim K = {worst} (lemma iii: <= 48; conjecture: <= 36)")
