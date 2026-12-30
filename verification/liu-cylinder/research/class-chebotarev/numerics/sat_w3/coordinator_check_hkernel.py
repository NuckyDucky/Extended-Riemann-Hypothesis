"""Coordinator's independent check of the H-kernel bound (argument (ii) in STATUS.md).

This script was written separately from the agent's scripts. It checks two things.

1. Over F_q (q = 2 or 3), it enumerates every similarity class of r x r matrices from
   elementary divisors: for each monic irreducible f, a partition, with sum over f of
   deg f * |partition| = r. For each class it computes dim K_r(N), where
   K_r(N) = {W : W^T = W N}. It reports the class count and the maximum dimension.
2. Over F_2 it runs a direct check on the original 8 x 8 problem, with no reduction:
   dim {V : V^T = M V M'} for random and structured M, M'.

Usage: python coordinator_check_hkernel.py [q] [rmax] [samples]
"""
import random
import sys
from itertools import product

q = int(sys.argv[1]) if len(sys.argv) > 1 else 2
RMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
SAMPLES = int(sys.argv[3]) if len(sys.argv) > 3 else 3000

# ---------- polynomials over F_q as coefficient tuples (constant term first) ----------
def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % q
    return tuple(out)

def monic_polys(deg):
    for coeffs in product(range(q), repeat=deg):
        yield tuple(coeffs) + (1,)

def is_irreducible(f):
    n = len(f) - 1
    if n == 1:
        return True
    # f has no monic factor of degree 1..n//2  <=>  irreducible
    for d in range(1, n // 2 + 1):
        for g in monic_polys(d):
            if pdivides(g, f):
                return False
    return True

def pdivides(g, f):
    r = list(f)
    dg = len(g) - 1
    inv = pow(g[-1], q - 2, q)
    for i in range(len(r) - 1, dg - 1, -1):
        c = (r[i] * inv) % q
        if c:
            for j in range(dg + 1):
                r[i - dg + j] = (r[i - dg + j] - c * g[j]) % q
    return all(x == 0 for x in r[:dg])

IRR = {d: [f for f in monic_polys(d) if is_irreducible(f)] for d in range(1, RMAX + 1)}

def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def companion(g):
    n = len(g) - 1
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][n - 1] = (-g[i]) % q
        if i + 1 < n:
            C[i + 1][i] = 1
    return C

def block_diag(blocks):
    n = sum(len(b) for b in blocks)
    M = [[0] * n for _ in range(n)]
    o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                M[o + i][o + j] = b[i][j]
        o += len(b)
    return M

def classes(r):
    """Yield one representative N for each similarity class of r x r matrices over F_q."""
    irr = [(f, len(f) - 1) for d in range(1, r + 1) for f in IRR[d]]
    def rec(start, remaining, blocks):
        # recurse only on the irreducibles actually used, so the depth is at most r
        if remaining == 0:
            yield block_diag(blocks)
            return
        for idx in range(start, len(irr)):
            f, d = irr[idx]
            if d > remaining:
                break  # irr is sorted by degree
            for s in range(1, remaining // d + 1):
                for lam in partitions(s):
                    new = []
                    for e in lam:
                        g = (1,)
                        for _ in range(e):
                            g = pmul(g, f)
                        new.append(companion(g))
                    yield from rec(idx + 1, remaining - s * d, blocks + new)
    yield from rec(0, r, [])

# ---------- rank over F_q ----------
def rank_mod(rows, ncols):
    rows = [list(r) for r in rows]
    rk = 0
    col = 0
    nrows = len(rows)
    while rk < nrows and col < ncols:
        piv = None
        for i in range(rk, nrows):
            if rows[i][col] % q:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], q - 2, q)
        rows[rk] = [(x * inv) % q for x in rows[rk]]
        for i in range(nrows):
            if i != rk and rows[i][col] % q:
                c = rows[i][col]
                rows[i] = [(x - c * y) % q for x, y in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk

def dim_K(N):
    """dim {W : W^T - W N = 0} for r x r N."""
    r = len(N)
    idx = lambda i, j: i * r + j
    rows = []  # each row = image of basis element E_ij as a vector of length r^2
    for i in range(r):
        for j in range(r):
            v = [0] * (r * r)
            v[idx(j, i)] = (v[idx(j, i)] + 1) % q          # (E_ij)^T = E_ji
            for l in range(r):                               # - E_ij N : row i = row j of N
                v[idx(i, l)] = (v[idx(i, l)] - N[j][l]) % q
            rows.append(v)
    return r * r - rank_mod(rows, r * r)

def dim_direct(M, Mp):
    """dim {V : V^T - M V M' = 0} for 8 x 8 M, M' (no reduction)."""
    n = len(M)
    rows = []
    for b in range(n):
        for c in range(n):
            v = [0] * (n * n)
            v[c * n + b] = (v[c * n + b] + 1) % q              # (E_bc)^T = E_cb
            for a in range(n):                                  # - M E_bc M' : (a,d) -> M[a][b] M'[c][d]
                if M[a][b]:
                    for d in range(n):
                        if Mp[c][d]:
                            v[a * n + d] = (v[a * n + d] - M[a][b] * Mp[c][d]) % q
            rows.append(v)
    return n * n - rank_mod(rows, n * n)

if __name__ == "__main__":
    print(f"field F_{q}; irreducible counts by degree: " +
          ", ".join(f"{d}:{len(IRR[d])}" for d in range(1, RMAX + 1)))
    overall = 0
    for r in range(1, RMAX + 1):
        cnt = 0
        best = -1
        argbest = []
        for N in classes(r):
            cnt += 1
            k = dim_K(N)
            if k > best:
                best, argbest = k, [N]
            elif k == best:
                argbest.append(N)
        is_identity = [all(N[i][j] == (1 if i == j else 0) for i in range(r) for j in range(r))
                       for N in argbest]
        overall = max(overall, best)
        print(f"r={r}: classes={cnt}, max dim K={best}, r(r+1)/2={r*(r+1)//2}, "
              f"attained by {len(argbest)} class(es), identity among them: {any(is_identity)}")
    print(f"OVERALL max over r<={RMAX}: {overall}  (bound used in STATUS.md: 36)")
    if q == 2 and SAMPLES:
        rnd = random.Random(20261224)
        worst = 0
        for s in range(SAMPLES):
            n = 8
            mode = s % 3
            M = [[rnd.randrange(q) for _ in range(n)] for _ in range(n)]
            Mp = [[rnd.randrange(q) for _ in range(n)] for _ in range(n)]
            if mode == 1:  # low-rank M
                rr = rnd.randrange(0, 9)
                M = [[(1 if (i == j and i < rr) else 0) for j in range(n)] for i in range(n)]
            if mode == 2:  # M' near identity
                Mp = [[(1 if i == j else 0) ^ (1 if rnd.random() < 0.05 else 0) for j in range(n)]
                      for i in range(n)]
            worst = max(worst, dim_direct(M, Mp))
        I8 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
        print(f"direct 8x8 check: {SAMPLES} samples, max dim = {worst}; M=M'=I gives {dim_direct(I8, I8)}")
