"""Core objects for the dense-projection computation (24 Dec 2026).

Mirrors the Lean definitions in
  push-20261224/verification/cylinder-crossing/
    CylinderRelation.lean   target, read, Separates
    CylinderProjection.lean measure, joint, tr, liftTest, project
    CylinderContrast.lean   outer, combine, weight
    CylinderSandwich.lean   cost = dim(t1 a) * dim(third t a)
    CylinderScale.lean      load, Full
    CylinderCore.lean       Dense (unit-bounded tests only)

A term is a dict with widths u, v (u+v <= w) and four faces
A[a,i,y], B[b,i,x], C[c,k,x], D[d,k,y], each an int64 array of shape
(N, 2^u, 2^v).  The contraction (Term.contract a b c d) is
    T(a,b,c,d) = sum_{i,k,x,y} A[a,i,y] B[b,i,x] C[c,k,x] D[d,k,y].
read t ((a,b),(c,d)) = T(a,b,c,d);  target((a,b),(c,d)) = [a=c][b=d].

Everything here is computation, not proof.
"""
import numpy as np
import flint

# ---------------------------------------------------------------- terms

def make_term(w, u, v, A, B, C, D, kind):
    N = 1 << w
    for F in (A, B, C, D):
        assert F.shape == (N, 1 << u, 1 << v), (F.shape, N, u, v)
    assert u + v <= w
    return dict(w=w, u=u, v=v, A=np.asarray(A, np.int64), B=np.asarray(B, np.int64),
                C=np.asarray(C, np.int64), D=np.asarray(D, np.int64), kind=kind)


def binary(t):
    """Lean `Binary`: every face entry has absolute value <= 1."""
    return all(np.abs(t[k]).max(initial=0) <= 1 for k in 'ABCD')


def read(t, x):
    """read t ((a,b),(c,d)) = contract a b c d, computed entry by entry."""
    (a, b), (c, d) = x
    return int(np.sum(t['A'][a] * (t['B'][b] @ t['C'][c].T @ t['D'][d])))


def full_tensor(t):
    """T[a,b,c,d] for all four letters (N^4 entries), exact int64."""
    A, B, C, D = t['A'], t['B'], t['C'], t['D']
    BC = np.einsum('bix,ckx->bcik', B, C)            # sum over x
    BCD = np.einsum('bcik,dky->bcdiy', BC, D)        # sum over k
    return np.einsum('aiy,bcdiy->abcd', A, BCD)      # sum over i,y


def slice_d(t, q):
    """T[a,b,c,q] for all a,b,c (N^3 entries)."""
    A, B, C, D = t['A'], t['B'], t['C'], t['D']
    BC = np.einsum('bix,ckx->bcik', B, C)
    BCD = np.einsum('bcik,ky->bciy', BC, D[q])
    return np.einsum('aiy,bciy->abc', A, BCD)


def target_tensor(N):
    Y = np.zeros((N, N, N, N), np.int64)
    for a in range(N):
        for b in range(N):
            Y[a, b, a, b] = 1
    return Y

# ---------------------------------------------------------------- joint

def block(t, F):
    """N x N block of joint: block[b,d] = sum_{a,c} F[a,c] T(a,b,c,d)
    (= measure F (read t) b d), computed through the factorisation
    block = Bhat . Phi~ . Dhat^T with Phi[i,y,k,x] = sum F[a,c] A[a,i,y] C[c,k,x]."""
    U, V = 1 << t['u'], 1 << t['v']
    N = t['A'].shape[0]
    Af = t['A'].reshape(N, U * V)                     # a,(i,y)
    Cf = t['C'].reshape(N, U * V)                     # c,(k,x)
    Phi = (Af.T @ np.asarray(F, Af.dtype) @ Cf).reshape(U, V, U, V)   # i,y,k,x
    Phit = Phi.transpose(0, 3, 2, 1).reshape(U * V, U * V)            # (i,x),(k,y)
    Bf = t['B'].reshape(N, U * V)                     # b,(i,x)
    Df = t['D'].reshape(N, U * V)                     # d,(k,y)
    return Bf @ Phit @ Df.T


def joint(terms, F):
    """joint t F : rows b, columns (j,d).  Exact int64 (caller keeps |F| <= N^2, w <= 8)."""
    return np.concatenate([block(t, F) for t in terms], axis=1)


def joint_float(terms, F):
    F = np.asarray(F, float)
    out = []
    for t in terms:
        U, V = 1 << t['u'], 1 << t['v']
        N = t['A'].shape[0]
        Af = t['A'].reshape(N, U * V).astype(float)
        Cf = t['C'].reshape(N, U * V).astype(float)
        Phi = (Af.T @ F @ Cf).reshape(U, V, U, V).transpose(0, 3, 2, 1).reshape(U * V, U * V)
        out.append(t['B'].reshape(N, U * V).astype(float) @ Phi @ t['D'].reshape(N, U * V).astype(float).T)
    return np.concatenate(out, axis=1)


def joint_direct(tensors, F):
    """Same matrix from the full tensors: sum_{a,c} F[a,c] T_j[a,b,c,d]."""
    return np.concatenate([np.einsum('ac,abcd->bd', F, T) for T in tensors], axis=1)


def tr(F):
    return int(np.trace(F))

# ---------------------------------------------------------------- ranks

def rank_exact(M):
    """Rational rank (Lean `dim`) via FLINT fmpz_mat (exact integer arithmetic)."""
    M = np.asarray(M)
    if M.size == 0:
        return 0
    return flint.fmpz_mat(M.shape[0], M.shape[1], [int(x) for x in M.ravel()]).rank()


P1 = 2147483629   # primes below 2^31
P2 = 2147483587


def rank_modp(M, p=P1):
    """Rank over F_p; always <= rational rank."""
    M = np.asarray(M)
    if M.size == 0:
        return 0
    return flint.nmod_mat(M.shape[0], M.shape[1], [int(x) % p for x in M.ravel()], p).rank()


def left_kernel_int(M):
    """Integer basis (rows, LLL-reduced) of {f in Z^n : f^T M = 0}, M an n x m integer matrix."""
    M = np.asarray(M)
    n = M.shape[0]
    ker, _ = kernel_lattice(M.T, n)
    return ker

# batched rank mod a small prime for many small matrices (exhaustive enumeration)

def _modinv_vec(x, p):
    r = np.ones_like(x)
    base = x % p
    e = p - 2
    while e:
        if e & 1:
            r = (r * base) % p
        base = (base * base) % p
        e >>= 1
    return r


def batched_rank_modp(X, p):
    """X: int64 (Bt, n, m) with entries reduced mod p (p < 2^31). Returns rank over F_p per batch."""
    X = X.copy() % p
    Bt, n, m = X.shape
    used = np.zeros((Bt, n), bool)
    rank = np.zeros(Bt, np.int64)
    ar = np.arange(Bt)
    for c in range(m):
        cand = (X[:, :, c] != 0) & ~used
        has = cand.any(1)
        if not has.any():
            continue
        piv = np.argmax(cand, axis=1)
        idx = ar[has]
        pr = piv[has]
        prow = X[idx, pr, :]                                   # (h, m)
        inv = _modinv_vec(prow[:, c], p)
        prow = (prow * inv[:, None]) % p
        X[idx, pr, :] = prow
        fac = X[idx, :, c].copy()                              # (h, n)
        fac[np.arange(len(idx)), pr] = 0
        X[idx] = (X[idx] - (fac[:, :, None] * prow[:, None, :]) % p) % p
        used[idx, pr] = True
        rank[idx] += 1
    return rank

# ---------------------------------------------------------------- Dense pieces

def load(t, s, w):
    return min(2 ** (2 * t['v'] + (2 * w - s)), 2 ** (2 * t['u'] + s))


def full(terms, w):
    """Lean `Full`: for all s <= 2w, 2^(2w) < 2 * sum_j load(t_j, s). Returns (ok, worst slack)."""
    worst = None
    for s in range(2 * w + 1):
        tot = 2 * sum(load(t, s, w) for t in terms)
        slack = tot - 2 ** (2 * w)
        worst = slack if worst is None else min(worst, slack)
    return worst > 0, worst


def contrast_faces(t, g, h):
    """combine t g h at letter 0: A' = sum_a g_a A_a,  C' = sum_c h_c C_c."""
    Ap = np.tensordot(np.asarray(g, np.int64), t['A'], axes=(0, 0))
    Cp = np.tensordot(np.asarray(h, np.int64), t['C'], axes=(0, 0))
    return Ap, Cp


def weight(t, g, h):
    """Lean `weight t g h` = dim(A') * dim(third) ; third is C' transposed (same rank)."""
    Ap, Cp = contrast_faces(t, g, h)
    return rank_exact(Ap) * rank_exact(Cp)

# ---------------------------------------------------------------- lift and verify

def lifted_witness_check(terms, F, f, q, tensors=None):
    """f~(a,b,c,d) = [d=q] f_b F[a,c] (Lean liftTest F f q).
    Checks <f~, T_j> = 0 for all j from independently computed tensor slices,
    and <f~, Y> = f_q tr F != 0 by direct summation over the target.
    Returns a dict of exact integers."""
    N = len(f)
    f = np.array([int(x) for x in f], dtype=object)
    Fo = np.array([[int(x) for x in row] for row in np.asarray(F)], dtype=object)
    lift_slice = np.einsum('b,ac->abc', f, Fo)       # f~(a,b,c,q); zero for d != q
    pair = []
    for j, t in enumerate(terms):
        S = tensors[j][:, :, :, q] if tensors is not None else slice_d(t, q)
        pair.append(int(np.sum(lift_slice * S.astype(object))))
    # target pairing: sum over all x of f~(x) Y(x); Y(a,b,c,d)=[a=c][b=d], f~ supported on d=q
    ytot = 0
    for a in range(N):
        for b in range(N):
            # x = ((a,b),(a,b)) has d = b; f~ nonzero only if b = q
            if b == q:
                ytot += int(f[b]) * int(Fo[a, a])
    maxf = max(abs(int(x)) for x in f)
    maxF = max(abs(int(x)) for x in Fo.ravel())
    max_entry = int(np.max(np.abs(lift_slice))) if lift_slice.size else 0
    return dict(pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=ytot,
                expected_target=int(f[q]) * int(sum(Fo[a, a] for a in range(N))),
                max_entry=max_entry, max_f=maxf, max_F=maxF,
                support=int(np.count_nonzero(lift_slice != 0)))

# ---------------------------------------------------------------- saturated integer kernels

def _indep_rows(M, rng=None):
    """Integer matrix with the same rational row space as M and exactly rank(M) rows."""
    M = np.asarray(M, dtype=object)
    rk = flint.fmpz_mat(M.shape[0], M.shape[1], [int(x) for x in M.ravel()]).rank() if M.size else 0
    if rk == 0:
        return np.zeros((0, M.shape[1]), dtype=object), 0
    if M.shape[0] == rk:
        return M, rk
    rng = rng or np.random.default_rng(0)
    for _ in range(10):
        S = rng.integers(-2, 3, size=(rk, M.shape[0])).astype(object)
        Mc = S.dot(M)
        if flint.fmpz_mat(rk, M.shape[1], [int(x) for x in Mc.ravel()]).rank() == rk:
            return Mc, rk
    raise RuntimeError('compression failed')


def kernel_lattice(M, n, max_lll=400, rng=None):
    """LLL-reduced basis of the saturated lattice {x in Z^n : M x = 0}.

    FLINT's nullspace() returns vectors scaled by a common denominator, which span a
    sublattice of finite index; LLL on that sublattice cannot find the short vectors.
    Here: compress M to rank(M) independent rows M', then LLL the embedding
    [I_n | lam * M'^T] and keep the rows whose M'-part vanishes (Cohen, Alg. 2.7.2-style).
    Returns (basis rows as Python-int lists, saturated flag)."""
    M = np.asarray(M, dtype=object).reshape(-1, n) if np.size(M) else np.zeros((0, n), dtype=object)
    Mc, rk = _indep_rows(M, rng)
    if rk == 0:
        return [[int(i == j) for j in range(n)] for i in range(n)], True
    if rk == n:
        return [], True
    if n <= max_lll:
        lam = 1 << 48
        for _ in range(4):
            rows = [[int(i == j) for j in range(n)] + [lam * int(Mc[k, i]) for k in range(rk)] for i in range(n)]
            Lm = flint.fmpz_mat(rows).lll()
            ker = []
            for k in range(Lm.nrows()):
                if all(int(Lm[k, n + c]) == 0 for c in range(rk)):
                    ker.append([int(Lm[k, i]) for i in range(n)])
            if len(ker) == n - rk:
                return ker, True
            lam <<= 32
    # fallback: primitive nullspace vectors (may span a non-saturated sublattice)
    A = flint.fmpz_mat(rk, n, [int(x) for x in Mc.ravel()])
    X, nul = A.nullspace()
    out = []
    from math import gcd
    for k in range(nul):
        v = [int(X[i, k]) for i in range(n)]
        g = 0
        for x in v:
            g = gcd(g, abs(x))
        out.append([x // g for x in v] if g > 1 else v)
    return out, False
