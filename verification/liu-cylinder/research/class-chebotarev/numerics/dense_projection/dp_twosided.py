"""Two-sided and fully general integer tests (added at the coordinator's request).

S6  two-sided test  f(a,b,c,d) = F(a,c) * H(b,d).
    <f, Y>   = tr F * tr H
    <f, T_j> = sum_{b,d} H(b,d) M_j(F)(b,d),  M_j(F)(b,d) = joint(t,F)[b,(j,d)].
    For fixed F these are r linear conditions on the N^2 unknowns H.  An H with
    tr H != 0 exists iff the identity matrix is not in span_Q{M_j(F)}.
    Short H: integer kernel basis (FLINT nullspace) + LLL (FLINT), shortest basis
    vector with tr H != 0 (and pairwise sums/differences).  For N^2 > 256 the kernel
    is taken on random supports (all diagonal cells + random off-diagonal cells).

S7  fully general test: integer f on all N^4 words with <f,T_j> = 0 for all j and
    <f,Y> != 0, minimal height.  Height 1 is the least possible.  First a profile
    collision search (two words with the same readings (T_1..T_r) but different Y
    give f = e_x - e_x'), then LLL on the whole kernel lattice for N^4 <= 256.
Every witness is verified directly against the full tensors.  Computation, not proof.
"""
import numpy as np
import flint
import dp_core as C


def lll_kernel(Mrows, n, max_dim_for_lll=400):
    """Integer basis of {x in Z^n : M x = 0}, LLL-reduced when the kernel is small enough."""
    ker, sat = C.kernel_lattice(np.asarray(Mrows, dtype=object), n, max_lll=max_dim_for_lll)
    return [np.array(v, dtype=object) for v in ker]


def _hmax(v):
    return max(abs(int(x)) for x in v)


def blocks_of(terms, F):
    N = F.shape[0]
    J = C.joint(terms, F)
    return [J[:, j * N:(j + 1) * N] for j in range(len(terms))]


def two_sided(terms, F, rng, tensors=None, trials=12):
    N = F.shape[0]
    Ms = blocks_of(terms, F)
    Mmat = np.stack([m.ravel() for m in Ms])                    # r x N^2
    vecI = np.eye(N, dtype=np.int64).ravel()
    r0 = C.rank_exact(Mmat)
    r1 = C.rank_exact(np.vstack([Mmat, vecI[None]]))
    rep = dict(F=F.tolist(), max_F=int(np.max(np.abs(F))), tr_F=int(np.trace(F)), sum_F=int(F.sum()),
               rank_M=r0, identity_in_span=bool(r1 == r0))
    if r1 == r0:
        rep['blocked'] = True
        return rep
    rep['blocked'] = False
    diag = [a * N + a for a in range(N)]
    best = None
    if N * N <= 256:
        cands = lll_kernel(Mmat, N * N)
        rep['kernel_mode'] = 'full kernel, LLL'
        supports = [(list(range(N * N)), cands)]
    else:
        rep['kernel_mode'] = 'random supports (%d), LLL' % trials
        supports = []
        off = [p for p in range(N * N) if p not in set(diag)]
        for _ in range(trials):
            k = min(len(off), 3 * len(terms) + N)
            S = sorted(diag + list(rng.choice(off, k, replace=False)))
            sub = Mmat[:, S]
            supports.append((S, lll_kernel(sub, len(S))))
    for S, ker in supports:
        pool = list(ker)
        short = sorted(ker, key=_hmax)[:12]
        pool += [a + b for i, a in enumerate(short) for b in short[i + 1:]]
        pool += [a - b for i, a in enumerate(short) for b in short[i + 1:]]
        for v in pool:
            H = np.zeros(N * N, dtype=object)
            H[S] = v
            trH = int(sum(H[d] for d in diag))
            if trH == 0 or not any(H):
                continue
            h = _hmax(H)
            if best is None or h < best[0]:
                best = (h, H.reshape(N, N))
    if best is None:
        rep['found'] = False
        return rep
    H = np.array([[int(x) for x in row] for row in best[1]], np.int64)
    rep.update(found=True, H=H.tolist(), max_H=int(best[0]), tr_H=int(np.trace(H)),
               max_f=int(np.max(np.abs(F))) * int(best[0]))
    rep['verify'] = verify_product(terms, F, H, tensors)
    return rep


def verify_product(terms, F, H, tensors=None):
    """Direct check of f(a,b,c,d) = F(a,c) H(b,d) against every T_j and Y."""
    N = F.shape[0]
    hF, hH = int(np.max(np.abs(F))), int(np.max(np.abs(H)))
    pair = []
    for j, t in enumerate(terms):
        T = tensors[j] if tensors is not None else C.full_tensor(t)
        # exact: sum_{a,b,c,d} F[a,c] H[b,d] T[a,b,c,d]; int64 when the worst-case sum fits, else Python ints
        if hF * hH * max(1, int(np.max(np.abs(T)))) * N ** 4 < 2 ** 62:
            inner = np.einsum('bd,abcd->ac', H.astype(np.int64), T)
            pair.append(int(np.sum(F.astype(np.int64) * inner)))
        else:
            inner = np.einsum('bd,abcd->ac', H.astype(object), T.astype(object))
            pair.append(int(np.sum(F.astype(object) * inner)))
    Y = C.target_tensor(N).astype(object)
    ytot = int(np.sum(F.astype(object) * np.einsum('bd,abcd->ac', H.astype(object), Y)))
    return dict(pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=ytot,
                expected=int(np.trace(F)) * int(np.trace(H)), ok=bool(all(p == 0 for p in pair) and ytot != 0),
                max_f=int(np.max(np.abs(F))) * int(np.max(np.abs(H))))


def default_Fs(N, rng, extra=None):
    """A few F with tr F != 0: diagonal ones, sum-zero unit ones (off-diagonal mass), height N ones."""
    E = np.eye(N, dtype=np.int64)
    Fs = {}
    Fs['E00'] = np.outer(E[0], E[0])
    Fs['I'] = np.eye(N, dtype=np.int64)
    F = np.outer(E[0], E[0]).copy(); F[0, 1] = -1; Fs['E00-E01'] = F
    F = np.outer(E[0], E[0]).copy(); F[1, 0] = -1; Fs['E00-E10'] = F
    F = np.outer(E[0] - E[1], E[0] - E[1]); Fs['(e0-e1)(e0-e1)^T'] = F
    Fs['N*I-J'] = N * np.eye(N, dtype=np.int64) - np.ones((N, N), np.int64)
    F = -np.outer(E[0], np.ones(N, np.int64)); F[0, 0] += N; Fs['N*E00-e0 1^T'] = F
    for k in range(2):
        while True:
            F = rng.integers(-1, 2, (N, N)) * (rng.random((N, N)) < 0.3)
            s = int(F.sum()); a, c = 0, 1
            F[a, c] -= s                      # make the total sum zero
            if np.trace(F) != 0 and np.max(np.abs(F)) <= N:
                break
        Fs['random_sum0_%d' % k] = F
    if extra:
        Fs.update(extra)
    return Fs

# ------------------------------------------------------------------ S7

def general_test(terms, tensors, N, lll_max_n=256):
    n = N ** 4
    Tm = np.stack([T.ravel() for T in tensors])                 # r x N^4
    Y = C.target_tensor(N).ravel()
    rep = dict(unknowns=n, equations=len(terms))
    # (i) profile collisions -> height-1 witness
    prof = {}
    hit = None
    for x in range(n):
        key = tuple(int(v) for v in Tm[:, x])
        slot = prof.setdefault(key, [None, None])      # first word with Y=0, first with Y=1
        if slot[int(Y[x])] is None:
            slot[int(Y[x])] = x
        if slot[0] is not None and slot[1] is not None:
            hit = (slot[1], slot[0])
            break
    if hit is not None:
        f = np.zeros(n, np.int64); f[hit[0]] = 1; f[hit[1]] = -1
        rep['collision'] = dict(words=[np.unravel_index(h, (N,) * 4) for h in hit])
        rep['collision']['words'] = [[int(z) for z in wd] for wd in rep['collision']['words']]
    else:
        rep['collision'] = None
        f = None
    # (ii) LLL on the whole kernel
    if n <= lll_max_n:
        ker = lll_kernel(Tm, n)
        best = None
        for v in ker:
            if int(np.dot(v, Y.astype(object))) != 0:
                h = _hmax(v)
                if best is None or h < best[0]:
                    best = (h, v)
        rep['lll_min_height'] = None if best is None else int(best[0])
        if f is None and best is not None:
            f = np.array([int(z) for z in best[1]], np.int64)
    if f is None:
        rep['found'] = False
        return rep
    pair = [int(np.dot(Tm[j].astype(object), f.astype(object))) for j in range(len(terms))]
    yp = int(np.dot(Y.astype(object), f.astype(object)))
    rep.update(found=True, height=int(np.max(np.abs(f))), support=int(np.count_nonzero(f)),
               verify=dict(pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=yp,
                           ok=bool(all(p == 0 for p in pair) and yp != 0)))
    return rep
