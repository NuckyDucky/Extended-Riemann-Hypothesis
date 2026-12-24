"""kappa_r = max over ALL r x r matrices N over F2 (similarity classes, singular included) of
dim K_r(N), K_r(N) = {W in M_r : W^T = W N}.  With M = I_r (+) 0 by gauge, the kernel of X - H on the
{14}|{23} flattening is isomorphic to K_r(M'_11) (r = rank M), so rank(X - H) >= 64 - kappa_8 for every H term."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hterm_kernel as hk   # reuses class enumeration helpers (runs its own main once on import)
import numpy as np
irr_all = [2] + hk.irr        # add p = x for singular matrices
def classes_all(n):
    ps = [p for p in irr_all if hk.deg(p) <= n]
    def rec(i, rem):
        if rem == 0: yield []; return
        if i == len(ps): return
        p = ps[i]; d = hk.deg(p)
        yield from rec(i + 1, rem)
        for size in range(1, rem // d + 1):
            for lam in hk.partitions(size):
                for tail in rec(i + 1, rem - d * size):
                    yield [(p, lam)] + tail
    yield from rec(0, n)
res = {}
for r in range(1, 9):
    best = (-1, None); cnt = 0
    for cl in classes_all(r):
        blocks = []
        for p, lam in cl:
            for j in lam:
                f = 1
                for _ in range(j): f = hk.pmul(f, p)
                blocks.append(hk.companion(f))
        N = hk.block_diag(blocks); cnt += 1
        dk = hk.dimK(N)
        if dk > best[0]: best = (dk, [(bin(p), lam) for p, lam in cl])
    res[r] = dict(similarity_classes=cnt, kappa=best[0], argmax=best[1], r_r_plus_1_over_2=r * (r + 1) // 2)
    print('r', r, 'classes', cnt, 'kappa_r', best[0], 'r(r+1)/2', r * (r + 1) // 2, 'argmax', best[1], flush=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'hterm_kernel_all.json'), 'w'), indent=1, default=str)
