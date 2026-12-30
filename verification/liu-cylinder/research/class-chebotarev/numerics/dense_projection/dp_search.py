"""Search for integer F with |F| <= N^B, tr F != 0 and 2*rank(joint t F) <= N.

Heuristics (all candidates are re-ranked exactly with FLINT before being reported):
  S0  exhaustive over all F in [-N^B, N^B]^(N x N)            (only N = 2)
  S1  structured integer families (kI - J, permutations, bitwise Kronecker products
      of 2x2 integer matrices with entries <= 2^B, so height <= 2^(Bw) = N^B, ...)
  S2  rank-one F = g h^T, with g and h short vectors (LLL) in integer kernels of
      randomly chosen linear conditions that lower rank(sum g_a A_a), rank(sum h_c C_c)
  S3  fixed left-kernel subspaces V (dim N/2): exact linear solve for F with
      V^T joint(F) = 0, test whether tr is forced to 0, LLL for short solutions
  S4  real alternating minimisation of the tail energy sum_{i>N/2} sigma_i(joint F)^2
      subject to tr F = 1 (evidence about real solutions, any height)
  S5  integer local search with entries in [-N^B, N^B]
Computation, not proof.
"""
import itertools
import numpy as np
import flint
import dp_core as C

Q20 = 1048573


def height(F):
    return int(np.max(np.abs(F)))


class Tracker:
    """Keeps the best (lowest exact rank) F per method."""
    def __init__(self, terms, w, H):
        self.terms, self.w, self.N, self.H = terms, w, 1 << w, H
        self.best = {}          # method -> (rank, F)
        self.evals = {}

    def consider(self, F, method, exact=False):
        F = np.asarray(F, np.int64)
        if np.trace(F) == 0 or height(F) > self.H or height(F) == 0:
            return None
        J = C.joint(self.terms, F)
        r = C.rank_modp(J)                   # lower bound for rational rank
        self.evals[method] = self.evals.get(method, 0) + 1
        cur = self.best.get(method)
        if cur is None or r < cur[0] or exact:
            rq = C.rank_exact(J)
            if cur is None or rq < cur[0]:
                self.best[method] = (rq, F.copy())
            return rq
        return r

    def overall(self):
        m = min(self.best, key=lambda k: self.best[k][0])
        return m, self.best[m][0], self.best[m][1]

# ------------------------------------------------------------------ S0

def exhaustive_small(tr_, H):
    N = tr_.N
    assert N == 2
    vals = range(-H, H + 1)
    for e in itertools.product(vals, repeat=4):
        F = np.array(e, np.int64).reshape(2, 2)
        tr_.consider(F, 'S0_exhaustive')

# ------------------------------------------------------------------ S1

def structured(tr_, rng, n_kron=3000):
    N, H, w = tr_.N, tr_.H, tr_.w
    I = np.eye(N, dtype=np.int64); J = np.ones((N, N), np.int64)
    fam = []
    for k in sorted(set([2, 3, N - 1, N, N + 1, H])):
        if k <= H:
            fam += [k * I - J, k * I + J]
    fam += [I, J, N * I - J if N <= H else I]
    E = np.eye(N, dtype=np.int64)
    for a in range(N):
        fam.append(np.outer(E[a], E[a]))
        if N <= H:
            F = -np.outer(E[a], np.ones(N, np.int64)); F[a, a] += N; fam.append(F)   # N e_a e_a^T - e_a 1^T
            F = -np.outer(np.ones(N, np.int64), E[a]); F[a, a] += N; fam.append(F)
    for _ in range(200):
        P = I[rng.permutation(N)]
        if np.trace(P):
            fam.append(P)
        d = rng.integers(-H, H + 1, N)
        if d.sum():
            fam.append(np.diag(d))
    for F in fam:
        tr_.consider(F, 'S1_structured')
    # bitwise Kronecker products: each 2x2 factor has entries in [-m, m], m = 2^B
    m = 1
    while (2 * m) ** w <= H:
        m *= 2
    vals = range(-m, m + 1)
    all2 = [np.array(e, np.int64).reshape(2, 2) for e in itertools.product(vals, repeat=4)]
    for M2 in all2:                         # same factor on every bit
        F = np.ones((1, 1), np.int64)
        for _ in range(w):
            F = np.kron(F, M2)
        tr_.consider(F, 'S1_kron')
    for _ in range(n_kron):                 # mixed factors
        F = np.ones((1, 1), np.int64)
        for _ in range(w):
            F = np.kron(F, all2[int(rng.integers(len(all2)))])
        tr_.consider(F, 'S1_kron')

# ------------------------------------------------------------------ S2

def _int_kernel(rows, n):
    """LLL-reduced integer basis of {g in Z^n : R g = 0}."""
    if len(rows) == 0:
        return [list(r) for r in np.eye(n, dtype=np.int64)]
    ker, _ = C.kernel_lattice(np.array(rows, dtype=object), n)
    return ker


def _conditions(face, rng, budget):
    """Random linear conditions on g that force kernel vectors of sum_a g_a face[a]."""
    N, U, V = face.shape
    rows = []
    while True:
        if rng.random() < 0.5:     # (sum g_a A_a) x = 0 : U equations
            x = np.zeros(V, np.int64); x[int(rng.integers(V))] = 1
            if rng.random() < 0.3:
                x = rng.integers(-1, 2, V)
            new = np.einsum('aiy,y->ia', face, x)
        else:                      # y^T (sum g_a A_a) = 0 : V equations
            y = np.zeros(U, np.int64); y[int(rng.integers(U))] = 1
            if rng.random() < 0.3:
                y = rng.integers(-1, 2, U)
            new = np.einsum('aiy,i->ya', face, y)
        if len(rows) + len(new) > budget:
            return rows
        rows += [list(r) for r in new]


def rank_one_siegel(tr_, rng, trials=300):
    N, H = tr_.N, tr_.H
    terms = tr_.terms
    # terms ranked by their generic weight (min(2^u,2^v))^2: the expensive ones first
    wts = np.array([min(1 << t['u'], 1 << t['v']) ** 2 for t in terms], float)
    prob = wts / wts.sum()
    for _ in range(trials):
        vecs = []
        for side in ('A', 'C'):
            rows = []
            budget = int(rng.integers(N // 2, N))           # leave a kernel
            if rng.random() < 0.5:
                rows.append([1] * N)                         # sum g = 0 (kills sum(F) for F = g h^T)
            while len(rows) < budget:
                j = int(rng.choice(len(terms), p=prob))
                add = _conditions(terms[j][side], rng, budget - len(rows))
                if not add:
                    break
                rows += add
            ker = _int_kernel(rows, N)
            cand = [np.array(k, np.int64) for k in ker[:6]]
            if len(cand) >= 2:
                cand += [cand[0] + cand[1], cand[0] - cand[1]]
            vecs.append(cand)
        for g in vecs[0]:
            for h in vecs[1]:
                if g @ h != 0 and height(g) * height(h) <= H:
                    tr_.consider(np.outer(g, h), 'S2_rank_one')

# ------------------------------------------------------------------ S3

def walsh(N):
    w = N.bit_length() - 1
    return np.array([[(-1) ** bin(s & b).count('1') for b in range(N)] for s in range(N)], np.int64)


def subspace_family(N, rng, n_random=20):
    w = N.bit_length() - 1
    E = np.eye(N, dtype=np.int64)
    fams = []
    for l in range(w):
        lo = [b for b in range(N) if not (b >> l) & 1]
        fams.append(('bit%d=0' % l, E[lo]))
        fams.append(('bit%d=1' % l, E[[b | (1 << l) for b in lo]]))
        fams.append(('diff_bit%d' % l, np.array([E[b] - E[b | (1 << l)] for b in lo])))
        fams.append(('sum_bit%d' % l, np.array([E[b] + E[b | (1 << l)] for b in lo])))
    fams.append(('low_half', E[:N // 2])); fams.append(('high_half', E[N // 2:]))
    fams.append(('even', E[0::2])); fams.append(('odd', E[1::2]))
    Wm = walsh(N)
    for _ in range(n_random):
        S = rng.choice(N, N // 2, replace=False)
        fams.append(('coord_random', E[np.sort(S)]))
        perm = rng.permutation(N)
        fams.append(('diff_matching', np.array([E[perm[2 * i]] - E[perm[2 * i + 1]] for i in range(N // 2)])))
        fams.append(('walsh_random', Wm[rng.choice(N, N // 2, replace=False)]))
        fams.append(('sparse_random', rng.integers(-1, 2, (N // 2, N)) * (rng.random((N // 2, N)) < 0.3)))
    return fams


def subspace_solve(tr_, tensors, rng, n_random=20, max_report=5):
    """For each V: is there F (any height) with V^T joint(F) = 0 and tr F != 0?"""
    N, H = tr_.N, tr_.H
    trow = np.zeros(N * N, np.int64); trow[[a * N + a for a in range(N)]] = 1
    out = dict(tested=0, feasible=0, feasible_names=[], min_height_found=None)
    for name, V in subspace_family(N, rng, n_random):
        if np.linalg.matrix_rank(V.astype(float)) < N // 2:
            continue
        out['tested'] += 1
        Lr = np.concatenate([np.einsum('vb,abcd->vdac', V, T).reshape(-1, N * N) for T in tensors])
        # random integer compression S (exact over F_q certificate for the screening step)
        S = rng.integers(0, Q20, size=(N * N + 8, Lr.shape[0])).astype(float)
        SL = (S @ Lr.astype(float))
        assert np.max(np.abs(SL)) < 2 ** 52
        SL = SL.astype(np.int64) % Q20
        r1 = flint.nmod_mat(SL.shape[0], N * N, [int(x) for x in SL.ravel()], Q20).rank()
        SLt = np.vstack([SL, trow[None] % Q20])
        r2 = flint.nmod_mat(SLt.shape[0], N * N, [int(x) for x in SLt.ravel()], Q20).rank()
        if r2 == r1:
            continue                      # tr lies in the row space mod q: every solution has tr = 0 (screen)
        out['feasible'] += 1
        out['feasible_names'].append(name)
        ker, sat = C.kernel_lattice(Lr, N * N, max_lll=300, rng=rng)
        out.setdefault('saturated', []).append(bool(sat))
        for k in ker:
            F = np.array(k, np.int64).reshape(N, N)
            if np.trace(F) != 0:
                hF = height(F)
                out['min_height_found'] = hF if out['min_height_found'] is None else min(hF, out['min_height_found'])
                tr_.consider(F, 'S3_subspace')
    return out

# ------------------------------------------------------------------ S4

def basis_float(terms, N):
    out = np.empty((N * N, N, sum(N for _ in terms)), float)
    for a in range(N):
        for c in range(N):
            F = np.zeros((N, N)); F[a, c] = 1
            out[a * N + c] = C.joint_float(terms, F)
    return out


def als(terms, w, rng, restarts=6, iters=80, k=None, Mf=None):
    """min over real F (tr F = 1) of sum_{i>k} sigma_i^2 / sum sigma_i^2, k = N/2."""
    N = 1 << w
    k = N // 2 if k is None else k
    Mf = basis_float(terms, N) if Mf is None else Mf
    t = np.zeros(N * N); t[[a * N + a for a in range(N)]] = 1
    results = []
    starts = [np.eye(N)[0:1].T @ np.eye(N)[0:1]] + [rng.standard_normal((N, N)) for _ in range(restarts - 1)]
    for F0 in starts:
        f = F0.ravel() / max(1e-12, np.trace(F0)) if abs(np.trace(F0)) > 1e-9 else F0.ravel() + t / N
        f = f / (t @ f)
        hist = []
        for _ in range(iters):
            Jm = np.tensordot(f, Mf, 1)
            U, s, _ = np.linalg.svd(Jm, full_matrices=True)
            Ub = U[:, k:]
            A = np.einsum('bn,pbm->nmp', Ub, Mf).reshape(-1, N * N)
            G = A.T @ A
            G += np.eye(N * N) * 1e-13 * np.trace(G) / (N * N)
            y = np.linalg.solve(G, t)
            f = y / (t @ y)
            Jm = np.tensordot(f, Mf, 1)
            s = np.linalg.svd(Jm, compute_uv=False)
            ratio = float(np.sum(s[k:] ** 2) / np.sum(s ** 2))
            hist.append(ratio)
            if len(hist) > 5 and hist[-6] - hist[-1] < 1e-6 * hist[-1]:
                break
        Fm = f.reshape(N, N)
        tau = float(abs(np.trace(Fm)) / (np.sqrt(N) * np.linalg.norm(Fm)))
        results.append(dict(ratio=ratio, sigma=s.tolist(), trace_fraction=tau, iters=len(hist)))
    best = min(results, key=lambda d: d['ratio'])
    return dict(k=k, best_ratio=best['ratio'], best_trace_fraction=best['trace_fraction'],
                best_sigma_tail=best['sigma'][k:k + 3], best_sigma_head=best['sigma'][:3],
                restarts=[dict(ratio=d['ratio'], trace_fraction=d['trace_fraction'], iters=d['iters'])
                          for d in results])

# ------------------------------------------------------------------ S5

def local_search(tr_, rng, restarts=8, steps=300, seeds=None):
    N, H = tr_.N, tr_.H
    k = N // 2

    def score(F):
        Jm = C.joint(tr_.terms, F)
        s = np.linalg.svd(Jm.astype(float), compute_uv=False)
        tot = float(np.sum(s ** 2))
        return (C.rank_modp(Jm), float(np.sum(s[k:] ** 2) / tot) if tot else 1.0)

    starts = list(seeds or [])
    while len(starts) < restarts:
        F = np.zeros((N, N), np.int64)
        nz = rng.random((N, N)) < rng.choice([0.05, 0.2, 0.5])
        F[nz] = rng.integers(-H, H + 1, int(nz.sum()))
        F[0, 0] = max(1, F[0, 0])
        starts.append(F)
    for F in starts[:restarts]:
        F = np.asarray(F, np.int64).copy()
        if np.trace(F) == 0 or height(F) > H:
            continue
        cur = score(F)
        for _ in range(steps):
            F2 = F.copy()
            a, c = (int(x) for x in rng.integers(N, size=2))
            mv = rng.random()
            if mv < 0.4:
                F2[a, c] = 0
            elif mv < 0.7:
                F2[a, c] += int(rng.choice([-1, 1]))
            else:
                F2[a, c] = int(rng.integers(-H, H + 1))
            if np.trace(F2) == 0 or height(F2) > H or height(F2) == 0:
                continue
            s = score(F2)
            if s <= cur:
                F, cur = F2, s
        tr_.consider(F, 'S5_local', exact=True)

# ------------------------------------------------------------------ S8

def kill_cheap(tr_, tensors, rng, frac=0.5, combos=400, ls_restarts=4, ls_steps=200):
    """Zero, exactly, every block whose linear map F -> block_j(F) has small rank
    (e.g. the Dec 14 'transpose' product reading [b=d], whose block is sum(F) * I, or a
    hash counter, whose block is s_h(F) * [h(b)=h(d)]), skipping any whose kernel would
    force tr F = 0.  Then search the LLL-reduced integer lattice of the remaining F."""
    N, H = tr_.N, tr_.H
    n = N * N
    trow = np.zeros(n, np.int64); trow[[a * N + a for a in range(N)]] = 1
    maps = [T.transpose(1, 3, 0, 2).reshape(n, n) for T in tensors]   # rows (b,d), cols (a,c)
    ranks = [C.rank_modp(M) for M in maps]
    order = sorted(range(len(maps)), key=lambda j: ranks[j])
    chosen, rows = [], np.zeros((0, n), np.int64)
    for j in order:
        if ranks[j] > frac * n:
            break
        cand = np.vstack([maps[i] for i in chosen + [j]])      # fresh stack each time (no entry growth)
        if cand.shape[0] > n + 8:
            Sm = rng.integers(-2, 3, size=(n + 8, cand.shape[0]))
            comp = Sm @ cand
        else:
            comp = cand
        r0 = C.rank_modp(comp)
        r1 = C.rank_modp(np.vstack([comp, trow[None]]))
        if r1 > r0 and r0 < n - 1:
            chosen.append(j); rows = comp
    info = dict(map_ranks=ranks, killed=chosen)
    if not chosen:
        return info
    kz, sat = C.kernel_lattice(rows, n, max_lll=300)
    Z = np.array(kz, dtype=object)
    info['lattice_dim'] = int(len(kz)); info['lattice_saturated'] = bool(sat)
    small = [z for z in Z if max(abs(int(v)) for v in z) <= H]
    small = np.array(small, np.int64) if small else np.zeros((0, n), np.int64)
    info['basis_within_height'] = int(len(small))
    if len(small) == 0:
        return info
    for z in small:
        tr_.consider(z.reshape(N, N), 'S8_kill')
    # random sparse combinations of short lattice vectors
    for _ in range(combos):
        k = int(rng.integers(1, 4))
        idx = rng.choice(len(small), min(k, len(small)), replace=False)
        coef = rng.choice([-2, -1, 1, 2], len(idx))
        F = (coef[:, None] * small[idx]).sum(0).reshape(N, N)
        tr_.consider(F, 'S8_kill')
    # local search in lattice coordinates
    def score(F):
        Jm = C.joint(tr_.terms, F)
        s = np.linalg.svd(Jm.astype(float), compute_uv=False)
        tot = float(np.sum(s ** 2))
        return (C.rank_modp(Jm), float(np.sum(s[N // 2:] ** 2) / tot) if tot else 1.0)
    pool = small[:min(len(small), 80)]
    for _ in range(ls_restarts):
        c = np.zeros(len(pool), np.int64)
        trs = np.array([np.trace(z.reshape(N, N)) for z in pool])
        nz = np.nonzero(trs)[0]
        if len(nz) == 0:
            break
        c[int(rng.choice(nz))] = 1
        F = (c[:, None] * pool).sum(0).reshape(N, N); cur = score(F)
        for _ in range(ls_steps):
            c2 = c.copy(); c2[int(rng.integers(len(pool)))] += int(rng.choice([-1, 1]))
            F2 = (c2[:, None] * pool).sum(0).reshape(N, N)
            if np.trace(F2) == 0 or height(F2) > H or height(F2) == 0:
                continue
            s = score(F2)
            if s <= cur:
                c, F, cur = c2, F2, s
        tr_.consider(F, 'S8_kill', exact=True)
    return info
