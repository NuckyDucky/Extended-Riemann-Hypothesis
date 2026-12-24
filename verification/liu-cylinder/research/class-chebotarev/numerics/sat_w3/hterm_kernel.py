"""Exact linear algebra over F2 (hand-check aid, not a solver result).
For an H term with M, M' both invertible (rank 8 x 8), the gauge gives M = I and M' up to conjugacy.
On the {14}|{23} flattening, X - H acts as V -> V^T - V M'; its kernel K(M') = {V : V^T = V M'}.
A 7-term mix with one H term needs rank(X - H) <= (sum of the other terms' {14}|{23} ranks) =: B,
i.e. dim K(M') >= 64 - B.  This script enumerates ALL conjugacy classes of GL_8(F2) (rational canonical
forms) and reports max dim K, so a mix with 64 - B > max dim K is impossible in the rank-(8,8) case."""
import itertools, json, os
import numpy as np

def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a
def irreducible(p):
    d = p.bit_length() - 1
    if d < 1: return False
    for q in range(2, 1 << (d // 2 + 1)):
        if q.bit_length() - 1 >= 1 and q.bit_length() - 1 <= d // 2 and pmod(p, q) == 0:
            return False
    return True
irr = [p for p in range(3, 1 << 9) if p & 1 and irreducible(p)]   # exclude x (constant term 1)
def deg(p): return p.bit_length() - 1
def companion(f):
    d = deg(f); C = np.zeros((d, d), dtype=np.uint8)
    for i in range(1, d): C[i, i - 1] = 1
    for i in range(d): C[i, d - 1] = (f >> i) & 1
    return C
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest
def classes(n):
    # choose for each irreducible p a partition lam_p with sum deg(p)*|lam_p| = n
    ps = [p for p in irr if deg(p) <= n]
    def rec(i, rem):
        if rem == 0: yield []; return
        if i == len(ps): return
        p = ps[i]; d = deg(p)
        yield from rec(i + 1, rem)
        for size in range(1, rem // d + 1):
            for lam in partitions(size):
                for tail in rec(i + 1, rem - d * size):
                    yield [(p, lam)] + tail
    yield from rec(0, n)
def block_diag(blocks):
    n = sum(b.shape[0] for b in blocks); M = np.zeros((n, n), dtype=np.uint8); o = 0
    for b in blocks:
        k = b.shape[0]; M[o:o + k, o:o + k] = b; o += k
    return M
def rank2(A):
    A = A.copy() % 2; r = 0; rows, cols = A.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i, c]), None)
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]: A[i] ^= A[r]
        r += 1
        if r == rows: break
    return r
def dimK(Mp):
    n = Mp.shape[0]; rows = []
    # unknown V (n x n), equation V^T + V Mp = 0 ; column index of V[b,c] = b*n + c
    for a in range(n):
        for d in range(n):
            row = np.zeros(n * n, dtype=np.uint8)
            row[d * n + a] ^= 1                       # V^T[a,d] = V[d,a]
            for c in range(n):
                if Mp[c, d]: row[a * n + c] ^= 1       # (V Mp)[a,d] = sum_c V[a,c] Mp[c,d]
            rows.append(row)
    return n * n - rank2(np.array(rows))
out = {}
for n in (2, 4, 8):
    best = []; cnt = 0
    for cl in classes(n):
        blocks = []
        for p, lam in cl:
            for j in lam:
                f = 1
                for _ in range(j): f = pmul(f, p)
                blocks.append(companion(f))
        Mp = block_diag(blocks); cnt += 1
        dk = dimK(Mp)
        best.append((dk, [(bin(p), lam) for p, lam in cl]))
    best.sort(key=lambda t: -t[0])
    out[n] = dict(n_classes=cnt, max_dimK=best[0][0], top=best[:6])
    print('n =', n, 'classes:', cnt, 'max dim K:', best[0][0], 'top:', [b[0] for b in best[:8]], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'hterm_kernel.json'), 'w'), indent=1, default=str)
