"""kappa_r over F_p: max over all r x r matrices N (similarity classes = rational canonical forms) of
dim K_r(N), K_r(N) = {W : W^T = W N}.  usage: python hterm_kernel_fp.py P RMAX
(P = 2 reproduces hterm_kernel_all.py; P = 3 extends the H-kernel bound to F3.)"""
import sys, json, os, itertools
import numpy as np
sys.setrecursionlimit(100000)
P = int(sys.argv[1]); RMAX = int(sys.argv[2])

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % P
    return r
def pmod(a, m):
    a = a[:]
    while len(a) >= len(m):
        if a[-1]:
            f = a[-1] * pow(m[-1], P - 2, P) % P
            s = len(a) - len(m)
            for i, y in enumerate(m):
                a[s + i] = (a[s + i] - f * y) % P
        a.pop()
    return a
def monic(d):   # all monic polys of degree d, coefficient lists low->high
    for cs in itertools.product(range(P), repeat=d):
        yield list(cs) + [1]
irr = []
for d in range(1, RMAX + 1):
    for f in monic(d):
        ok = True
        for g in irr:
            if len(g) - 1 > d // 2: break
            if not any(pmod(f, g)): ok = False; break
        if ok: irr.append(f)
irr.sort(key=len)
def companion(f):
    d = len(f) - 1; C = np.zeros((d, d), dtype=np.int64)
    for i in range(1, d): C[i, i - 1] = 1
    for i in range(d): C[i, d - 1] = (-f[i]) % P
    return C
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest
def classes(n):
    ps = [p for p in irr if len(p) - 1 <= n]
    def rec(i, rem):
        if rem == 0: yield []; return
        if i == len(ps): return
        p = ps[i]; d = len(p) - 1
        if d > rem: return            # ps sorted by degree
        yield from rec(i + 1, rem)
        for size in range(1, rem // d + 1):
            for lam in partitions(size):
                for tail in rec(i + 1, rem - d * size):
                    yield [(p, lam)] + tail
    yield from rec(0, n)
def rank_p(A):
    A = A.copy() % P; r = 0; rows, cols = A.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i, c]), None)
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), P - 2, P)) % P
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r: A[i] = (A[i] - A[i, c] * A[r]) % P
        r += 1
        if r == rows: break
    return r
def dimK(N):
    n = N.shape[0]; rows = []
    for a in range(n):
        for d in range(n):
            row = np.zeros(n * n, dtype=np.int64)
            row[d * n + a] += 1
            for c in range(n):
                if N[c, d]: row[a * n + c] -= N[c, d]
            rows.append(row % P)
    return n * n - rank_p(np.array(rows))
res = {}
for r in range(1, RMAX + 1):
    best = (-1, None); cnt = 0; hist = {}
    for cl in classes(r):
        blocks = []
        for p, lam in cl:
            for j in lam:
                f = [1]
                for _ in range(j): f = pmul(f, p)
                blocks.append(companion(f))
        nn = sum(b.shape[0] for b in blocks); N = np.zeros((nn, nn), dtype=np.int64); o = 0
        for b in blocks:
            k = b.shape[0]; N[o:o + k, o:o + k] = b; o += k
        cnt += 1
        dk = dimK(N); hist[dk] = hist.get(dk, 0) + 1
        if dk > best[0]: best = (dk, [(p, lam) for p, lam in cl])
    top = sorted(hist.items(), reverse=True)[:4]
    res[r] = dict(similarity_classes=cnt, kappa=best[0], argmax=str(best[1]), top_values=top)
    print(f'p={P} r={r} classes={cnt} kappa={best[0]} r(r+1)/2={r*(r+1)//2} top={top} argmax={best[1]}', flush=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', f'hterm_kernel_F{P}.json'), 'w'), indent=1)
