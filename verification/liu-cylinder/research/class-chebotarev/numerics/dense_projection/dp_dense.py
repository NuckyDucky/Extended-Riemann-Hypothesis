"""Unit-bounded `Dense` tests (CylinderCore.Dense): Full, products, columns.

products: for all g,h in {-1,0,1}^N with sum g h != 0:  N < 2 * sum_j weight(t_j,g,h)
columns : for all F in {-1,0,1}^(N x N) with tr F != 0:  N < 2 * dim(joint t F)

Exhaustive where feasible (products: N <= 8; columns: N <= 4), otherwise a sample
(structured + random + local search).  Mod-p ranks are lower bounds for rational
ranks, so a mod-p pass certifies the inequality for that input; every reported
failure is re-checked with exact rank.  Computation, not proof.
"""
import itertools
import numpy as np
import dp_core as C

PSMALL = 2147483629


def all_unit_vectors(N):
    G = np.array(list(itertools.product((-1, 0, 1), repeat=N)), np.int64)
    return G


def _face_ranks_batched(G, face, p=PSMALL):
    """rank_p of sum_a G[k,a] face[a] for every row k of G."""
    N, U, V = face.shape
    X = (G @ face.reshape(N, U * V)).reshape(len(G), U, V)
    if U > V:
        X = X.transpose(0, 2, 1)
    return C.batched_rank_modp(X % p, p)

# ------------------------------------------------------------------ products

def products_exhaustive(terms, w):
    N = 1 << w
    G = all_unit_vectors(N)
    RA = np.stack([_face_ranks_batched(G, t['A']) for t in terms], 1)   # (|G|, r)
    RC = np.stack([_face_ranks_batched(G, t['C']) for t in terms], 1)
    best, arg = None, None
    for s in range(0, len(G), 1024):
        S = RA[s:s + 1024] @ RC.T
        mask = (G[s:s + 1024] @ G.T) != 0
        S = np.where(mask, S, np.iinfo(np.int64).max)
        k = np.unravel_index(np.argmin(S), S.shape)
        if best is None or S[k] < best:
            best, arg = int(S[k]), (s + k[0], k[1])
    g, h = G[arg[0]], G[arg[1]]
    exact = sum(C.weight(t, g, h) for t in terms)          # exact check at the minimiser
    return dict(mode='exhaustive', checked=int(len(G)) ** 2, min_sum_weight_lower=best,
                min_sum_weight_exact_at_argmin=exact, argmin_g=g.tolist(), argmin_h=h.tolist(),
                ok=bool(N < 2 * best))


def products_sampled(terms, w, rng, n_random=4000, restarts=12, steps=200):
    N = 1 << w
    cands = []
    E = np.eye(N, dtype=np.int64)
    for a in range(N):
        cands.append((E[a], E[a]))
    for _ in range(4 * N):
        a, b = rng.choice(N, 2, replace=False)
        s = int(rng.choice([-1, 1]))
        cands.append((E[a] + s * E[b], E[a]))
        cands.append((E[a], E[a] + s * E[b]))
    for _ in range(n_random):
        dens = rng.choice([0.1, 0.25, 0.5, 1.0])
        g = rng.integers(-1, 2, N) * (rng.random(N) < dens)
        h = rng.integers(-1, 2, N) * (rng.random(N) < dens)
        if g @ h != 0:
            cands.append((g, h))

    def score(g, h):
        return sum(C.weight(t, g, h) for t in terms)

    scored = [(score(g, h), i) for i, (g, h) in enumerate(cands)]
    scored.sort()
    best = scored[0][0]
    bg, bh = cands[scored[0][1]]
    # local search from the best starts
    for _, i in scored[:restarts]:
        g, h = cands[i][0].copy(), cands[i][1].copy()
        cur = score(g, h)
        for _ in range(steps):
            g2, h2 = g.copy(), h.copy()
            vec = g2 if rng.random() < 0.5 else h2
            vec[int(rng.integers(N))] = int(rng.integers(-1, 2))
            if g2 @ h2 == 0:
                continue
            s = score(g2, h2)
            if s <= cur:
                g, h, cur = g2, h2, s
        if cur < best:
            best, bg, bh = cur, g, h
    return dict(mode='sampled', checked=len(cands) + restarts * steps, min_sum_weight=int(best),
                argmin_g=bg.tolist(), argmin_h=bh.tolist(), ok=bool(N < 2 * best))

# ------------------------------------------------------------------ columns

def _basis_blocks(terms, N):
    """M[a*N+c] = joint(E_ac), int64 (N^2, N, rN)."""
    out = []
    for a in range(N):
        for c in range(N):
            F = np.zeros((N, N), np.int64); F[a, c] = 1
            out.append(C.joint(terms, F))
    return np.stack(out)


def columns_exhaustive(terms, w, rng, chunk=1 << 20, stop_on_fail=True):
    N = 1 << w
    thr = N // 2                       # need rank > N/2
    if N == 2:
        best, argF, nfail = None, None, 0
        for vals in itertools.product((-1, 0, 1), repeat=4):
            F = np.array(vals, np.int64).reshape(2, 2)
            if C.tr(F) == 0:
                continue
            r = C.rank_exact(C.joint(terms, F))
            if best is None or r < best:
                best, argF = r, F
            nfail += r <= thr
        return dict(mode='exhaustive', checked=81, min_rank=best, argmin_F=argF.tolist(),
                    n_fail=int(nfail), ok=bool(best > thr))
    assert N == 4
    # Certificate: for random L (3 x N), R (rN x 3) mod q, det(L J(F) R) != 0 mod q
    # implies rank_Q J(F) >= 3.  J(F) is linear in F, so L J(F) R = sum F_ac K_ac.
    q = 1048573                                                   # prime < 2^20
    M = _basis_blocks(terms, N)                                   # (16, 4, 4r)
    Lm = rng.integers(0, q, size=(3, N))
    Rm = rng.integers(0, q, size=(M.shape[2], 3))
    K = np.stack([(((Lm @ m) % q) @ Rm) % q for m in M]).reshape(N * N, 9)
    total = 3 ** (N * N)
    diag = [a * N + a for a in range(N)]
    flagged, exact_fail, checked, low_exact = 0, None, 0, 0
    for s in range(0, total, chunk):
        idx = np.arange(s, min(total, s + chunk), dtype=np.int64)
        Fm = np.empty((len(idx), N * N), np.int64)
        x = idx.copy()
        for k in range(N * N):
            Fm[:, k] = x % 3 - 1
            x //= 3
        Fm = Fm[Fm[:, diag].sum(1) != 0]
        checked += len(Fm)
        X = (Fm @ K) % q
        a, b, c, d, e, f, g, h, i = (X[:, k] for k in range(9))
        det = (a * ((e * i - f * h) % q) - b * ((d * i - f * g) % q) + c * ((d * h - e * g) % q)) % q
        low = np.nonzero(det == 0)[0]
        flagged += len(low)
        for j in low:
            F = Fm[j].reshape(N, N)
            r = C.rank_exact(C.joint(terms, F))
            if r <= thr:
                low_exact += 1
                if exact_fail is None:
                    exact_fail = dict(F=F.tolist(), rank=r)
                if stop_on_fail:
                    break
        if exact_fail and stop_on_fail:
            break
    return dict(mode='exhaustive' if not (exact_fail and stop_on_fail) else 'exhaustive-stopped-at-failure',
                checked=int(checked), flagged_det_zero=int(flagged),
                n_rank_le_half_exact=int(low_exact), exact_failure=exact_fail,
                ok=bool(exact_fail is None))


def tail_ratio(Jf, k):
    s = np.linalg.svd(Jf, compute_uv=False)
    tot = float(np.sum(s ** 2))
    return float(np.sum(s[k:] ** 2) / tot) if tot > 0 else 1.0


def unit_structured(N, rng, extra=200):
    E = np.eye(N, dtype=np.int64)
    out = [np.outer(E[a], E[a]) for a in range(N)]
    out.append(np.eye(N, dtype=np.int64))
    out.append(np.ones((N, N), np.int64))
    for _ in range(extra):
        a, b = rng.choice(N, 2, replace=False)
        s = int(rng.choice([-1, 1]))
        F = np.outer(E[a], E[a]); F[a, b] = s; out.append(F)
        F = np.outer(E[a], E[a]); F[b, a] = s; out.append(F)
        F = np.outer(E[a], E[a]) + s * np.outer(E[b], E[b]);
        if np.trace(F): out.append(F)
        P = np.eye(N, dtype=np.int64)[rng.permutation(N)]
        if np.trace(P): out.append(P)
        d = rng.choice([-1, 1], N)
        if d.sum(): out.append(np.diag(d))
        g = rng.integers(-1, 2, N); h = rng.integers(-1, 2, N)
        if g @ h: out.append(np.outer(g, h))
    # bitwise Kronecker products of 2x2 unit matrices
    w = N.bit_length() - 1
    for _ in range(extra):
        F = np.ones((1, 1), np.int64)
        for _ in range(w):
            F = np.kron(F, rng.integers(-1, 2, (2, 2)))
        if np.trace(F): out.append(F)
    return out


def columns_sampled(terms, w, rng, n_random=3000, restarts=10, steps=300):
    N = 1 << w
    thr = N // 2
    cands = unit_structured(N, rng)
    for _ in range(n_random):
        dens = rng.choice([0.02, 0.05, 0.15, 0.4, 1.0])
        F = rng.integers(-1, 2, (N, N)) * (rng.random((N, N)) < dens)
        if np.trace(F) == 0:
            F[int(rng.integers(N)), :] *= 0
            a = int(rng.integers(N)); F[a, a] = 1
        if np.trace(F):
            cands.append(F)

    def score(F):
        J = C.joint(terms, F)
        return C.rank_modp(J), tail_ratio(J.astype(float), thr)

    scored = sorted(((score(F), i) for i, F in enumerate(cands)), key=lambda z: z[0])
    best, argF = scored[0][0], cands[scored[0][1]]
    for _, i in scored[:restarts]:
        F = cands[i].copy(); cur = score(F)
        for _ in range(steps):
            F2 = F.copy()
            a, c = (int(x) for x in rng.integers(N, size=2))
            F2[a, c] = int(rng.integers(-1, 2))
            if np.trace(F2) == 0:
                continue
            s = score(F2)
            if s <= cur:
                F, cur = F2, s
        if cur < best:
            best, argF = cur, F
    exact = C.rank_exact(C.joint(terms, argF))
    return dict(mode='sampled', checked=len(cands) + restarts * steps, min_rank_modp=int(best[0]),
                exact_rank_at_argmin=exact, tail_at_argmin=best[1], argmin_F=argF.tolist(),
                ok=bool(exact > thr))


def dense_report(terms, w, rng, sample_kw=None):
    sample_kw = sample_kw or {}
    N = 1 << w
    ok_full, slack = C.full(terms, w)
    rep = dict(full=dict(ok=bool(ok_full), worst_slack=int(slack)))
    if not ok_full:
        rep['dense'] = False
        return rep
    rep['products'] = products_exhaustive(terms, w) if N <= 8 else products_sampled(terms, w, rng, **sample_kw.get('products', {}))
    if not rep['products']['ok']:
        rep['dense'] = False
        return rep
    rep['columns'] = columns_exhaustive(terms, w, rng) if N <= 4 else columns_sampled(terms, w, rng, **sample_kw.get('columns', {}))
    rep['dense'] = bool(rep['columns']['ok'])
    rep['dense_check_exhaustive'] = bool(N <= 4)
    return rep
