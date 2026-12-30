"""Numerical check (random faces over F2, w = 3) of the per-term bounds used in subst_lemma.py.
Term map on the {14}|{23} flattening: input V(b,c), output O(a,d) = sum_{b,c} Term(a,b,c,d) V(b,c).
Checks, for random Q in F2^8 (dim m) and inputs V = p q^T (p in F2^8, q in Q):
  H:      dim rowspace of outputs <= m
  (2,1):  dim rowspace <= 2*min(4,2m);  restricted (gamma(q) in F^4 (x) L'): <= 2*min(4,m)
  (1,2):  dim image <= 4;  restricted (gamma(q) in L (x) F^4): <= 2
  V:      dim image <= 1"""
import numpy as np, itertools, json, os
rng = np.random.default_rng(7)
N = 8

def rank2(rows):
    rows = [int(''.join(map(str, r)), 2) for r in rows if any(r)]
    basis = []
    for x in rows:
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return len(basis)

def span_basis(vecs):
    return rank2(vecs)

def term_out(F, V):
    A, B, C, D = (np.array(F[k]) for k in 'ABCD')
    return np.einsum('aiy,bix,ckx,dky,bc->ad', A, B, C, D, V) % 2

def rand_term(u, v):
    return {k: rng.integers(0, 2, (N, 2 ** u, 2 ** v)) for k in 'ABCD'}

def rand_subspace(m, inside=None):
    # inside: list of basis vectors of an ambient subspace (default F2^8)
    while True:
        if inside is None:
            Bm = rng.integers(0, 2, (m, N))
        else:
            coef = rng.integers(0, 2, (m, len(inside)))
            Bm = (coef @ np.array(inside)) % 2
        if rank2(Bm.tolist()) == m:
            return Bm

def preimage_basis(lin, sub_ok):
    # brute force over F2^8: all q with sub_ok(lin(q)); returns basis of that subspace
    vs = [np.array(q) for q in itertools.product([0, 1], repeat=N) if sub_ok(lin(np.array(q)))]
    basis = []
    for v in vs:
        if rank2([b.tolist() for b in basis] + [v.tolist()]) > len(basis):
            basis.append(v)
    return basis

worst = {}
def rec(key, val, bound):
    w = worst.setdefault(key, [0, bound])
    w[0] = max(w[0], val)
    assert val <= bound, (key, val, bound)

for trial in range(30):
    for m in range(1, 9):
        Q = rand_subspace(m)
        P = np.eye(N, dtype=int)
        # H term
        F = rand_term(3, 0)
        rows = []
        for p in P:
            for q in Q:
                rows += term_out(F, np.outer(p, q)).tolist()
        rec(f'H m={m}', span_basis(rows), m)
        # (2,1) term rows
        F = rand_term(2, 1)
        rows = []
        for p in P:
            for q in Q:
                rows += term_out(F, np.outer(p, q)).tolist()
        rec(f'(2,1) rows m={m}', span_basis(rows), 2 * min(4, 2 * m))
        # (1,2) image
        F = rand_term(1, 2)
        outs = [term_out(F, np.outer(p, q)).reshape(-1).tolist() for p in P for q in Q]
        rec(f'(1,2) image m={m}', span_basis(outs), 4)
        # V term image
        F = rand_term(0, 3)
        outs = [term_out(F, np.outer(p, q)).reshape(-1).tolist() for p in P for q in Q]
        rec(f'V image m={m}', span_basis(outs), 1)
    # restricted (2,1): gamma(q)_{k,x} = sum_c q_c C_c(k,x) in F^4 (x) span(e_0)  <=> column x=1 vanishes
    F = rand_term(2, 1)
    C = np.array(F['C'])
    pre = preimage_basis(lambda q: np.einsum('c,ckx->kx', q, C) % 2, lambda g: not g[:, 1].any())
    for m in range(1, len(pre) + 1):
        Q = rand_subspace(m, pre)
        rows = []
        for p in np.eye(N, dtype=int):
            for q in Q:
                rows += term_out(F, np.outer(p, q)).tolist()
        rec(f'(2,1) restricted rows m={m} (pre dim {len(pre)})', span_basis(rows), 2 * min(4, m))
    # restricted (1,2): gamma(q) in L (x) F^4 with L = span(e_0)  <=> row k=1 vanishes
    F = rand_term(1, 2)
    C = np.array(F['C'])
    pre = preimage_basis(lambda q: np.einsum('c,ckx->kx', q, C) % 2, lambda g: not g[1, :].any())
    for m in range(1, len(pre) + 1):
        Q = rand_subspace(m, pre)
        outs = [term_out(F, np.outer(p, q)).reshape(-1).tolist() for p in np.eye(N, dtype=int) for q in Q]
        rec(f'(1,2) restricted image m={m} (pre dim {len(pre)})', span_basis(outs), 2)
print(json.dumps(worst, indent=0))
json.dump(worst, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'subst_lemma_check.json'), 'w'), indent=1)
print('all bounds hold')
