"""Is V^perp spanned by its rank-one elements F(a,c)H(b,d)?

V = span of the products T_j in Q^{N^4}. L = V^perp. Two-sided tests are the elements of L that
are rank one across the (a,c)|(b,d) split. Sample F, take a basis of the H-kernel, collect the
F (x) H vectors, and compare the rank of the collection with dim L. Everything is mod a prime P
(exact over F_P; agreement with Q is generic, not proved).
"""
import sys, json, random
import numpy as np
import flint
sys.path.insert(0, r'~\\ERH-Link\\class-chebotarev-20261223\\numerics\\dense_projection')
import dp_core, dp_lists

P = 2**31 - 1

def tensors(terms):
    return [dp_core.full_tensor(t).astype(np.int64) for t in terms]

def mat_rank(rows, ncols):
    if not rows: return 0
    M = flint.nmod_mat(len(rows), ncols, [int(x) % P for r in rows for x in r], P)
    return M.rank()

def kernel_basis(rows, n):
    # right kernel over F_P of the r x n matrix rows
    if not rows:
        return [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    M = flint.nmod_mat(len(rows), n, [int(x) % P for r in rows for x in r], P)
    X, nullity = M.nullspace()
    return [[int(X[i, j]) for i in range(n)] for j in range(nullity)]

def run(terms, N, samples, rng, mult=3):
    Ts = tensors(terms)
    n2 = N * N
    rankV = mat_rank([T.reshape(-1).tolist() for T in Ts], N ** 4)
    dimL = N ** 4 - rankV
    # index: f[a,b,c,d] = F[a,c] H[b,d]
    collected = []
    for s in range(samples):
        kind = s % 5
        F = np.zeros((N, N), np.int64)
        if kind == 0:
            F = rng.integers(-1, 2, size=(N, N))
        elif kind == 1:                      # E_aa - E_ac
            a, c = rng.integers(N, size=2); F[a, a] = 1
            if a != c: F[a, c] = -1
        elif kind == 2:                      # single entry E_ac (any a, c)
            a, c = rng.integers(N, size=2); F[a, c] = 1
        elif kind == 3:                      # permutation difference
            p1, p2 = rng.permutation(N), rng.permutation(N)
            F[np.arange(N), p1] += 1; F[np.arange(N), p2] -= 1
        else:                                # sparse random
            m = rng.random((N, N)) < 2.0 / N
            F = (rng.integers(-1, 2, size=(N, N)) * m).astype(np.int64)
        if not F.any(): continue
        # M_j(F)[b,d] = sum_{a,c} F[a,c] T_j[a,b,c,d]
        rows = [np.einsum('ac,abcd->bd', F, T).reshape(-1).tolist() for T in Ts]
        for h in kernel_basis(rows, n2):
            H = np.array(h, dtype=object).reshape(N, N)
            f = np.einsum('ac,bd->abcd', F.astype(object), H)
            collected.append([int(x) % P for x in f.reshape(-1)])
        if len(collected) > mult * dimL: break
    span = mat_rank(collected, N ** 4)
    return dict(N=N, r=len(terms), rankV=rankV, dimL=dimL, rank_one_span=span,
                spanned=(span == dimL), vectors=len(collected))

if __name__ == '__main__':
    rng = np.random.default_rng(7)
    out = []
    samples, mult = int(sys.argv[1]), int(sys.argv[2])
    widths = [int(v) for v in sys.argv[3].split(',')] if len(sys.argv) > 3 else [1, 2]
    nlists = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    for w in widths:
        N = 1 << w
        R = json.load(open(rf'~\\ERH-Link\\class-chebotarev-20261223\\numerics\\dense_projection\\results_w{w}.json'))
        for x in [y for y in R['lists'] if all(isinstance(v, dict) and v.get('ok') for v in y['dense'].values() if isinstance(v, dict))][:nlists]:
            m = x['meta']
            terms = (dp_lists.dec14_list(w, m['seed'], m['hash_count'], m['dense_count'])[0]
                     if m['family'] == 'dec14' else dp_lists.rand_list(w, m['r'], m['seed'], m.get('p', 0.5))[0])
            res = run(terms, N, samples=samples, rng=rng, mult=mult)
            res.update(family=m['family'], seed=m.get('seed'))
            out.append(res); print(res, flush=True)
    json.dump(out, open(f'rank_one_span_w{"".join(map(str, widths))}_m{mult}.json', 'w'), indent=1)
