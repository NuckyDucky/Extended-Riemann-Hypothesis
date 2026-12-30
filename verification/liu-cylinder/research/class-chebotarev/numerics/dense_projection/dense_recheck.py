"""Deterministic re-check of the unit-bounded columns condition on lists that the sampled
Dense test (N >= 8) accepted.

Family: rank-one unit F = g h^T with g, h in {-1,0,1}^N of support <= 2 and g.h != 0
  N = 8 : all such pairs (exhaustive over this family)
  N >= 16: all F = g g^T (support <= 2), plus 20000 random pairs from the family.
A hit (2 * rank(joint t F) <= N) means the list is NOT Dense; the lifted witness
f~ = [d=q] f_b F(a,c) is built and verified directly.  Computation, not proof.
Usage: python -B dense_recheck.py W     -> recheck_w{W}.json
"""
import itertools, json, sys, time
from pathlib import Path
import numpy as np
import dp_core as C
import run_dense_projection as RD

HERE = Path(__file__).parent


def sparse_unit_vectors(N):
    out = []
    E = np.eye(N, dtype=np.int64)
    for a in range(N):
        out.append(E[a])
    for a, b in itertools.combinations(range(N), 2):
        for s in (1, -1):
            out.append(E[a] + s * E[b])
    return out


def main(w):
    N = 1 << w
    R = json.loads((HERE / ('results_w%d.json' % w)).read_text())
    rng = np.random.default_rng(777 + w)
    G = sparse_unit_vectors(N)
    out = dict(w=w, N=N, family=('all g h^T, supp g, supp h <= 2' if N == 8 else
                                 'all g g^T (supp <= 2) + 20000 random g h^T from the same family'), lists=[])
    for e in R['lists']:
        if not e['dense']['dense']:
            continue
        m = e['meta']
        fam = m['family']
        kw = (dict(seed=m['seed'], hash_count=m['hash_count'], dense_count=m['dense_count']) if fam == 'dec14'
              else dict(r=m['r'], seed=m['seed'], p=m['p']))
        terms, _ = RD.build(w, fam, kw)
        t0 = time.time()
        if N == 8:
            pairs = [(g, h) for g in G for h in G if g @ h != 0]
        else:
            pairs = [(g, g) for g in G]
            for _ in range(20000):
                g = G[int(rng.integers(len(G)))]; h = G[int(rng.integers(len(G)))]
                if g @ h != 0:
                    pairs.append((g, h))
        best, argF = None, None
        for g, h in pairs:
            F = np.outer(g, h)
            r = C.rank_modp(C.joint(terms, F))
            if best is None or r < best:
                best, argF = r, F
                if 2 * r <= N:
                    break
        exact = C.rank_exact(C.joint(terms, argF))
        rec = dict(list=dict(family=fam, **kw), checked=len(pairs), min_rank=int(exact), F=argF.tolist() if N <= 16 else None,
                   counterexample=bool(2 * exact <= N), seconds=round(time.time() - t0, 1))
        if rec['counterexample']:
            tensors = [C.full_tensor(t) for t in terms] if w <= 5 else None
            lw = RD.lift(terms, argF, tensors)
            rec['lifted_witness'] = {k: v for k, v in lw.items() if k != 'f'} if lw else None
        out['lists'].append(rec)
        print(rec['list'], rec['min_rank'], rec['counterexample'], rec['seconds'], flush=True)
    (HERE / ('recheck_w%d.json' % w)).write_text(json.dumps(out, indent=1, default=int))


if __name__ == '__main__':
    main(int(sys.argv[1]))
