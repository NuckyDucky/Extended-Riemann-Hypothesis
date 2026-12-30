"""Separator-adversary game for two-sided tests f = F(a,c) H(b,d)  (24 Dec 2026).

Reuses ../dense_projection (dp_core: make_term, full_tensor, kernel_lattice;
dp_twosided: verify_product).  Computation, not proof.

Flattening.  For a product T put Fl[(a,c),(b,d)] = T(a,b,c,d)  (n x n, n = N^2).
  F-side probe F:  rows u_j = vec(F) @ Fl_j   (= vec M_j(F)),  escape iff iota not in span{u_j}
  H-side probe H:  rows u_j = Fl_j @ vec(H)   (= vec M'_j(H)), escape iff iota not in span{u_j}
iota = vec(I_N).  An escape gives a rational witness: the other factor is any kernel vector
with nonzero trace (LLL-short).  Every reported witness is re-checked by verify_product
(full-tensor contraction) and by a direct pairing with Y.
"""
import sys, time, itertools, hashlib
from fractions import Fraction
from pathlib import Path
import numpy as np
import flint

DP = Path(__file__).resolve().parent.parent / 'dense_projection'
sys.path.insert(0, str(DP))
import dp_core as C          # noqa: E402
import dp_twosided as T2     # noqa: E402
import dp_lists as L         # noqa: E402

# ------------------------------------------------------------------ exact decomposition of Y

EPS = np.array([[0, 1], [-1, 0]], np.int64)       # eps(0,1)=1, eps(1,0)=-1
I2 = np.eye(2, dtype=np.int64)


def _u_face(M):      # local face of a u-type bit: shape (2, 2, 1), entry M[letter, i]
    return M.reshape(2, 2, 1)


def _v_face(M):      # local face of a v-type bit: shape (2, 1, 2), entry M[letter, y]
    return M.reshape(2, 1, 2)


def bit_terms(option):
    """The two one-bit products of Y_1 = [a=c][b=d] for option 'alpha' or 'beta'.
    alpha: Y = d_ab d_cd  - eps(a,d) eps(b,c)      (u-type + v-type)
    beta : Y = d_ad d_bc  + eps(a,b) eps(c,d)      (v-type + u-type)"""
    if option == 'alpha':
        P = ('u', _u_face(I2), _u_face(I2), _u_face(I2), _u_face(I2))
        # -eps(a,d) eps(b,c):  A(a,y) = -[y=a], D(d,y) = eps(y,d);  B(b,x) = [x=b], C(c,x) = eps(x,c)
        E = ('v', _v_face(-I2), _v_face(I2), _v_face(EPS.T.copy()), _v_face(EPS.T.copy()))
        return [P, E]
    Q = ('v', _v_face(I2), _v_face(I2), _v_face(I2), _v_face(I2))
    # eps(a,b) eps(c,d):  A(a,i) = [i=a], B(b,i) = eps(i,b);  C(c,k) = [k=c], D(d,k) = eps(k,d)
    R = ('u', _u_face(I2), _u_face(EPS.T.copy()), _u_face(I2), _u_face(EPS.T.copy()))
    return [Q, R]


def decomposition(w, options=None):
    """2^w products (entries in {-1,0,1}, u+v = w) whose sum is exactly Y."""
    options = options or ['alpha'] * w
    per_bit = [bit_terms(o) for o in options]
    terms = []
    for choice in itertools.product((0, 1), repeat=w):
        faces = [np.ones((1, 1, 1), np.int64) for _ in range(4)]
        for t, c in enumerate(choice):
            loc = per_bit[t][c]
            faces = [np.kron(faces[k], loc[1 + k]) for k in range(4)]
        A, B, Cc, D = faces
        u = int(round(np.log2(A.shape[1]))); v = int(round(np.log2(A.shape[2])))
        terms.append(C.make_term(w, u, v, A, B, Cc, D, kind='dec'))
    return terms


# ------------------------------------------------------------------ symmetries that fix Y

def gauge(t, pa, sa, pb, sb):
    """Signed permutation on letters a and c, another on b and d (orthogonal, so Y is fixed)."""
    A = sa[:, None, None] * t['A'][pa]
    Cc = sa[:, None, None] * t['C'][pa]
    B = sb[:, None, None] * t['B'][pb]
    D = sb[:, None, None] * t['D'][pb]
    return C.make_term(t['w'], t['u'], t['v'], A, B, Cc, D, t['kind'])


def _tr(X):
    return X.transpose(0, 2, 1).copy()


def rotate(t):
    """T'(a,b,c,d) = T(b,c,d,a): faces (D^T, A^T, B^T, C^T), u <-> v."""
    return C.make_term(t['w'], t['v'], t['u'], _tr(t['D']), _tr(t['A']), _tr(t['B']), _tr(t['C']), t['kind'])


def reflect(t):
    """T'(a,b,c,d) = T(c,b,a,d): faces (C^T, B^T, A^T, D^T), u <-> v."""
    return C.make_term(t['w'], t['v'], t['u'], _tr(t['C']), _tr(t['B']), _tr(t['A']), _tr(t['D']), t['kind'])


def random_signed_perm(N, rng):
    return rng.permutation(N), rng.choice(np.array([-1, 1], np.int64), N)


def gauged_decomposition(w, rng, tag):
    N = 1 << w
    opts = [str(rng.choice(['alpha', 'beta'])) for _ in range(w)]
    terms = decomposition(w, opts)
    pa, sa = random_signed_perm(N, rng)
    pb, sb = random_signed_perm(N, rng)
    nrot = int(rng.integers(4)); refl = bool(rng.integers(2))
    out = []
    for t in terms:
        t2 = gauge(t, pa, sa, pb, sb)
        for _ in range(nrot):
            t2 = rotate(t2)
        if refl:
            t2 = reflect(t2)
        t2['kind'] = 'dec'
        t2['src'] = tag
        out.append(t2)
    return out, dict(options=opts, rot=nrot, refl=refl)


def transpose_products(w):
    """At even w: the Dec 14 products reading [b=d] and [a=c] (blind to the other pair)."""
    assert w % 2 == 0
    faces = L.dense_terms(w, w + 3, np.random.default_rng(0))[w + 1:w + 3]
    out = []
    for f, name in zip(faces, ('blind_bd', 'blind_ac')):
        t = L.faces_to_term(w, f, name)
        t['src'] = name
        out.append(t)
    return out


def random_product(w, rng, p=0.5, signed=False):
    N = 1 << w
    v = int(rng.integers(w + 1)); u = w - v
    fs = []
    for _ in range(4):
        X = (rng.random((N, 1 << u, 1 << v)) < p).astype(np.int64)
        if signed:
            X *= rng.choice(np.array([-1, 1], np.int64), X.shape)
        fs.append(X)
    t = C.make_term(w, u, v, *fs, kind='random')
    t['src'] = 'random'
    return t


def flat(T):
    """Fl[(a,c),(b,d)] = T[a,b,c,d]."""
    N = T.shape[0]
    return T.transpose(0, 2, 1, 3).reshape(N * N, N * N)


def thash(T):
    return hashlib.sha1(np.ascontiguousarray(T).tobytes()).hexdigest()[:16]


# ------------------------------------------------------------------ exact helpers

def fmpz(M):
    M = np.asarray(M)
    return flint.fmpz_mat(M.shape[0], M.shape[1], [int(x) for x in M.ravel()])


def exact_escape(Kint, iota):
    """iota not in the rational row span of Kint?"""
    if Kint.shape[0] == 0:
        return True
    r0 = fmpz(Kint).rank()
    r1 = fmpz(np.vstack([Kint, iota[None]])).rank()
    return r1 > r0


def hmax(v):
    return max(abs(int(x)) for x in v) if len(v) else 0


def short_trace_vector(Kint, n, diag, rng, full_limit=300, trials=6):
    """Short integer x with Kint x = 0 and sum_{p in diag} x_p != 0 (LLL).  None if none found."""
    supports = []
    if n <= full_limit:
        supports.append(list(range(n)))
    else:
        off = [p for p in range(n) if p not in set(diag)]
        for _ in range(trials):
            k = min(len(off), 3 * Kint.shape[0] + 2 * len(diag))
            supports.append(sorted(list(diag) + list(rng.choice(off, k, replace=False))))
    best = None
    dset = set(diag)
    for S in supports:
        sub = Kint[:, S]
        if sub.shape[0] == 0:
            ker = [[int(i == j) for j in range(len(S))] for i in range(len(S))]
        else:
            ker, _ = C.kernel_lattice(sub.astype(object), len(S), max_lll=full_limit + 50)
        ker = [np.array(v, dtype=object) for v in ker]
        dmask = np.array([p in dset for p in S])
        short = sorted(ker, key=hmax)[:14]
        pool = list(ker) + [a + b for i, a in enumerate(short) for b in short[i + 1:]] \
            + [a - b for i, a in enumerate(short) for b in short[i + 1:]]
        for v in pool:
            tr_ = int(sum(v[dmask]))
            if tr_ == 0:
                continue
            h = hmax(v)
            if best is None or h < best[0]:
                x = np.zeros(n, dtype=object); x[S] = v
                best = (h, x)
        if best is not None and best[0] == 1:
            break
    if best is None:
        return None
    return np.array([int(z) for z in best[1]], np.int64)


# ------------------------------------------------------------------ separator

class Separator:
    def __init__(self, terms, w, rng):
        self.w, self.N, self.n = w, 1 << w, 1 << (2 * w)
        self.terms = terms
        self.rng = rng
        self.tensors = [C.full_tensor(t) for t in terms]
        n = self.n
        self.Fl = np.stack([flat(T) for T in self.tensors]) if terms else np.zeros((0, n, n), np.int64)
        self.Flf = self.Fl.astype(float)
        self.iota = np.eye(self.N, dtype=np.int64).ravel()
        self.diag = [a * self.N + a for a in range(self.N)]
        self.r = len(terms)
        self.FlF = self.Flf.transpose(1, 0, 2).reshape(n, self.r * n) if self.r else None
        self.FlH = self.Flf.transpose(2, 0, 1).reshape(n, self.r * n) if self.r else None

    def K_exact(self, p, side):
        p = np.asarray(p, np.int64)
        if self.r == 0:
            return np.zeros((0, self.n), np.int64)
        if side == 'F':
            return np.einsum('p,jpq->jq', p, self.Fl)
        return np.einsum('jpq,q->jp', self.Fl, p)

    def screen(self, P, side, chunk=2000):
        """Numerical escape screen for probes P (B, n): returns residual^2 / |iota|^2."""
        P = np.asarray(P, float)
        B = len(P)
        if self.r == 0:
            return np.ones(B)
        out = np.empty(B)
        iota = self.iota.astype(float)
        M = self.FlF if side == 'F' else self.FlH
        for s in range(0, B, chunk):
            K = (P[s:s + chunk] @ M).reshape(-1, self.r, self.n)
            u, sv, vh = np.linalg.svd(K, full_matrices=False)
            tol = np.maximum(sv[:, :1], 1e-300) * 1e-9
            keep = sv > tol
            proj = np.einsum('bkq,q->bk', vh, iota) * keep
            out[s:s + chunk] = 1.0 - np.sum(proj ** 2, axis=1) / float(iota @ iota)
        return out

    def witness_from_probe(self, p, side):
        p = np.asarray(p, np.int64)
        if int(p[self.diag].sum()) == 0:
            return None
        K = self.K_exact(p, side)
        if not exact_escape(K, self.iota):
            return dict(escape=False)
        x = short_trace_vector(K, self.n, self.diag, self.rng)
        if x is None:
            return dict(escape=True, found=False)
        if side == 'F':
            F, H = p.reshape(self.N, self.N), x.reshape(self.N, self.N)
        else:
            F, H = x.reshape(self.N, self.N), p.reshape(self.N, self.N)
        ver = verify(self, F, H)
        return dict(escape=True, found=bool(ver['ok']), F=F, H=H, height=int(np.abs(F).max() * np.abs(H).max()),
                    hF=int(np.abs(F).max()), hH=int(np.abs(H).max()), side=side, verify=ver)


def verify(sep, F, H):
    """Independent check: full-tensor pairings (dp_twosided.verify_product) and Y pairing."""
    F = np.asarray(F, np.int64); H = np.asarray(H, np.int64)
    if sep.r:
        v = T2.verify_product(sep.terms, F, H, sep.tensors)
    else:
        v = dict(pairings=[], all_zero=True)
    trF, trH = int(np.trace(F)), int(np.trace(H))
    N = len(F)
    ytot = sum(int(F[a, a]) * int(H[b, b]) for a in range(N) for b in range(N))
    return dict(all_zero=bool(v['all_zero']), y_pairing=ytot, ok=bool(v['all_zero'] and ytot != 0 and ytot == trF * trH),
                max_pairing=max([abs(x) for x in v['pairings']], default=0))


# ------------------------------------------------------------------ probe families

def fam_structured(N, rng, max_each=4000):
    n = N * N
    E = lambda a, c: (a * N + c)
    fams = {}
    X = []
    for a in range(N):
        v = np.zeros(n, np.int64); v[E(a, a)] = 1; X.append(v)
    fams['E_aa'] = np.array(X)
    X = []
    for a in range(N):
        for c in range(N):
            if a != c:
                for s in (-1, 1):
                    v = np.zeros(n, np.int64); v[E(a, a)] = 1; v[E(a, c)] = s; X.append(v)
                    v = np.zeros(n, np.int64); v[E(a, a)] = 1; v[E(c, a)] = s; X.append(v)
    fams['E_aa+-E_ac'] = np.array(X)
    X = []
    for a in range(N):
        for c in range(N):
            for c2 in range(N):
                if c != c2:
                    v = np.zeros(n, np.int64); v[E(a, a)] = 1; v[E(c, c2)] = -1; X.append(v)
    X = np.array(X)
    if len(X) > max_each:
        X = X[rng.choice(len(X), max_each, replace=False)]
    fams["E_aa-E_cc'"] = X
    X = []
    for a in range(N):
        for c in range(N):
            if a != c:
                v = np.zeros(n, np.int64); v[E(a, a)] = 1; v[E(c, c)] = 1; X.append(v)
    fams['E_aa+E_cc'] = np.array(X)
    X = [np.eye(N, dtype=np.int64).ravel()]
    for _ in range(min(max_each, 40 * N)):
        s, t = rng.permutation(N), rng.permutation(N)
        Ps = np.eye(N, dtype=np.int64)[s]; Pt = np.eye(N, dtype=np.int64)[t]
        for D in (Ps - Pt, np.eye(N, dtype=np.int64) - Pt, Ps):
            if np.trace(D) != 0:
                X.append(D.ravel())
    fams['perm_diff'] = np.unique(np.array(X), axis=0)
    X = []
    while len(X) < min(max_each, 60 * N):
        dens = rng.choice([0.03, 0.08, 0.2, 0.5])
        F = rng.integers(-1, 2, (N, N)) * (rng.random((N, N)) < dens)
        if np.trace(F) != 0:
            X.append(F.ravel())
    fams['random_sparse'] = np.array(X)
    X = []
    while len(X) < min(max_each, 30 * N):
        g = rng.integers(-1, 2, N); h = rng.integers(-1, 2, N)
        if g @ h != 0:
            X.append(np.outer(g, h).ravel())
    w = N.bit_length() - 1
    for _ in range(min(max_each, 30 * N)):
        F = np.ones((1, 1), np.int64)
        for _ in range(w):
            F = np.kron(F, rng.integers(-1, 2, (2, 2)))
        if np.trace(F) != 0:
            X.append(F.ravel())
    fams['rank1_kron'] = np.array(X)
    return fams


def unit_exhaustive_w2():
    """All F in {-1,0,1}^{4x4} with tr F > 0 (one of each pair F, -F; tr F != 0)."""
    vals = np.array(list(itertools.product((-1, 0, 1), repeat=16)), np.int8)
    tr_ = vals[:, [0, 5, 10, 15]].sum(1)
    return vals[tr_ > 0]


def kernel_probes(sep, side, max_vecs=6, pencil=True, pencil_pairs=60, extra_combos=None, joint=True):
    """F (H) in left (right) kernels of single flattenings, of pairs (joint kernels),
    of rational pencils q Fl_i - p Fl_j, and of supplied integer combinations sum c_j Fl_j."""
    n, r = sep.n, sep.r
    out = []
    if r == 0:
        return out
    Fl = sep.Fl
    mats = [('single%d' % j, Fl[j]) for j in range(r)]
    if joint:
        for i in range(r):
            for j in range(i + 1, r):
                mats.append(('joint%d_%d' % (i, j), np.concatenate([Fl[i], Fl[j]], axis=1 if side == 'F' else 0)))
    if pencil:
        import scipy.linalg as sla
        pairs = [(i, j) for i in range(r) for j in range(i + 1, r)]
        if len(pairs) > pencil_pairs:
            pairs = [pairs[k] for k in sep.rng.choice(len(pairs), pencil_pairs, replace=False)]
        for i, j in pairs:
            try:
                ev = sla.eigvals(sep.Flf[i], sep.Flf[j])
            except Exception:
                continue
            seen = set()
            for lam in ev:
                if not np.isfinite(lam) or abs(lam.imag) > 1e-7 or abs(lam.real) > 50:
                    continue
                fr = Fraction(float(lam.real)).limit_denominator(12)
                if abs(float(fr) - lam.real) > 1e-7 or fr == 0 or fr in seen:
                    continue
                seen.add(fr)
                mats.append(('pencil%d_%d_%s' % (i, j, fr), fr.denominator * Fl[i] - fr.numerator * Fl[j]))
    for name, c in (extra_combos or []):
        mats.append((name, np.tensordot(np.asarray(c, np.int64), Fl, axes=(0, 0))))
    for name, M in mats:
        A = M if side == 'F' else M.T          # x with x @ A = 0
        rows = A.T
        rk = fmpz(rows).rank()
        if rk >= n:
            continue
        ker, _ = C.kernel_lattice(rows.astype(object), n, max_lll=330)
        ker = [np.array(v, np.int64) for v in ker]
        ds = lambda v: int(v[sep.diag].sum())
        cand = [v for v in ker if ds(v) != 0]
        short = sorted(ker, key=lambda v: np.abs(v).max())[:8]
        cand += [a + b for i, a in enumerate(short) for b in short[i + 1:] if ds(a + b) != 0]
        cand = sorted(cand, key=lambda v: np.abs(v).max())[:max_vecs]
        out += [(name, v) for v in cand]
    return out


def am_search(sep, rng, restarts=8, iters=40, mus=(1.0, 1e-1, 1e-2, 1e-3, 1e-4, 1e-6)):
    """Real alternating minimisation of sum_j <F (x) H, T_j>^2, tr F = tr H = 1, ridge mu."""
    n, r = sep.n, sep.r
    iota = sep.iota.astype(float)
    res = []
    if r == 0:
        return res
    Fl = sep.Flf

    def solve(R, mu):
        G = R @ R.T + mu * np.eye(R.shape[0])
        z = (iota - R.T @ np.linalg.solve(G, R @ iota)) / mu
        return z / (iota @ z)
    for _ in range(restarts):
        F = rng.standard_normal(n); H = rng.standard_normal(n)
        F /= iota @ F; H /= iota @ H
        for mu in mus:
            for _ in range(iters):
                F = solve(np.einsum('jpq,q->jp', Fl, H), mu)
                H = solve(np.einsum('p,jpq->jq', F, Fl), mu)
        obj = float(np.sum((np.einsum('p,jpq,q->j', F, Fl, H)) ** 2))
        res.append((obj, float(np.linalg.norm(F)), float(np.linalg.norm(H)), F, H))
    return res


def rationalise_am(sep, F, dens=(1, 2, 3, 4, 6, 8, 12)):
    out = []
    s = np.abs(F).max()
    for q in dens:
        v = np.rint(F / s * q).astype(np.int64)
        if int(v[sep.diag].sum()) != 0:
            out.append(('am_round%d' % q, v))
    K = np.einsum('p,jpq->jq', F, sep.Flf)
    u, sv, vh = np.linalg.svd(K, full_matrices=True)
    combos = []
    for k in range(1, min(3, len(sv)) + 1):
        c = u[:, -k]
        c = c / np.abs(c).max()
        cr = [Fraction(float(x)).limit_denominator(4) for x in c]
        den = int(np.lcm.reduce([fr.denominator for fr in cr]))
        ci = np.array([int(fr * den) for fr in cr], np.int64)
        if np.any(ci):
            combos.append(('am_pencil%d' % k, ci))
    return out, combos


# ------------------------------------------------------------------ parallel screen (w = 2 exhaustive)

def _screen_worker(args):
    M, r, n, iota, P = args
    P = P.astype(float)
    K = (P @ M).reshape(-1, r, n)
    u, sv, vh = np.linalg.svd(K, full_matrices=False)
    keep = sv > np.maximum(sv[:, :1], 1e-300) * 1e-9
    proj = np.einsum('bkq,q->bk', vh, iota) * keep
    return 1.0 - np.sum(proj ** 2, axis=1) / float(iota @ iota)


def screen_parallel(sep, P, side, procs=10, chunk=25000):
    if sep.r == 0:
        return np.ones(len(P))
    from multiprocessing import Pool
    M = sep.FlF if side == 'F' else sep.FlH
    iota = sep.iota.astype(float)
    P8 = np.asarray(P, np.int8)
    jobs = [(M, sep.r, sep.n, iota, P8[s:s + chunk]) for s in range(0, len(P8), chunk)]
    with Pool(procs) as pool:
        res = pool.map(_screen_worker, jobs)
    return np.concatenate(res)


# ------------------------------------------------------------------ separator driver

def run_separator(sep, rng, budget):
    t0 = time.time()
    N, n = sep.N, sep.n
    rep = dict(r=sep.r, families={}, witnesses=[])
    escapes = []
    tried = 0
    fams = fam_structured(N, rng, max_each=budget.get('max_each', 4000))
    if budget.get('unit_exhaustive') and N == 4:
        fams['unit_exhaustive'] = unit_exhaustive_w2()
    for side in ('F', 'H'):
        for name, P in fams.items():
            t1 = time.time()
            if name == 'unit_exhaustive':
                res = screen_parallel(sep, P, side)
            else:
                res = sep.screen(P, side, chunk=budget.get('chunk', 2000))
            idx = np.nonzero(res > 1e-9)[0]
            tried += len(P)
            rep['families']['%s/%s' % (side, name)] = dict(tried=int(len(P)), escapes_numerical=int(len(idx)),
                                                            seconds=round(time.time() - t1, 2))
            if len(idx):
                hts = np.abs(P[idx]).max(1)
                order = idx[np.argsort(hts, kind='stable')]
                for k in order[:budget.get('keep_per_family', 40)]:
                    escapes.append(('%s/%s' % (side, name), side, np.asarray(P[k], np.int64)))
    if sep.r and budget.get('kernel', True):
        for side in ('F', 'H'):
            t1 = time.time()
            kp = kernel_probes(sep, side, pencil=budget.get('pencil', True), pencil_pairs=budget.get('pencil_pairs', 60),
                               joint=budget.get('joint', True))
            if kp:
                P = np.array([v for _, v in kp])
                res = sep.screen(P, side)
                idx = np.nonzero(res > 1e-9)[0]
                tried += len(P)
                rep['families']['%s/kernel' % side] = dict(tried=len(P), escapes_numerical=int(len(idx)),
                                                          seconds=round(time.time() - t1, 2))
                for k in idx[:budget.get('keep_per_family', 40)]:
                    escapes.append(('%s/kernel:%s' % (side, kp[k][0]), side, P[k]))
    am_info = None
    if sep.r and budget.get('am_restarts', 0) and (len(escapes) == 0 or budget.get('am_always')):
        t1 = time.time()
        am = am_search(sep, rng, restarts=budget['am_restarts'], iters=budget.get('am_iters', 40))
        am_info = dict(objs=[a[0] for a in am], normF=[a[1] for a in am], normH=[a[2] for a in am])
        cands, combos = [], []
        for obj, nf, nh, F, H in am:
            c1, c2 = rationalise_am(sep, F)
            cands += c1; combos += c2
        nesc = 0
        if cands:
            P = np.array([v for _, v in cands])
            res = sep.screen(P, 'F')
            for k in np.nonzero(res > 1e-9)[0]:
                escapes.append(('F/am:%s' % cands[k][0], 'F', P[k])); nesc += 1
            tried += len(P)
        kp = kernel_probes(sep, 'F', pencil=False, joint=False, extra_combos=combos) if combos else []
        kp = [x for x in kp if x[0].startswith('am_')]
        if kp:
            P2 = np.array([v for _, v in kp])
            res = sep.screen(P2, 'F')
            for k in np.nonzero(res > 1e-9)[0]:
                escapes.append(('F/am_kernel:%s' % kp[k][0], 'F', P2[k])); nesc += 1
            tried += len(P2)
        am_info.update(rational_candidates=len(cands) + len(kp), escapes_numerical=nesc, seconds=round(time.time() - t1, 2))
    rep['am'] = am_info
    rep['probes_tried'] = tried
    rep['escapes_numerical'] = len(escapes)
    by_fam = {}
    for fam, side, p in escapes:
        by_fam.setdefault(fam.split(':')[0], []).append((fam, side, p))
    sel = []
    for fam, lst in by_fam.items():
        lst = sorted(lst, key=lambda z: int(np.abs(z[2]).max()))
        sel += lst[:budget.get('exact_per_family', 3)]
    sel = sorted(sel, key=lambda z: int(np.abs(z[2]).max()))[:budget.get('exact_total', 24)]
    n_exact_escape = 0
    for fam, side, p in sel:
        wres = sep.witness_from_probe(p, side)
        if wres is None or not wres.get('escape'):
            continue
        n_exact_escape += 1
        if wres.get('found'):
            wres['family'] = fam
            rep['witnesses'].append(wres)
    rep['exact_checked'] = len(sel)
    rep['exact_escapes'] = n_exact_escape
    rep['witnesses'].sort(key=lambda z: (z['height'], z['hF'] + z['hH']))
    rep['found'] = bool(rep['witnesses'])
    rep['best_height'] = rep['witnesses'][0]['height'] if rep['witnesses'] else None
    rep['seconds'] = round(time.time() - t0, 2)
    rep['_escapes'] = escapes
    return rep


# ------------------------------------------------------------------ adversary

def candidate_pool(w, rng, n_gauges, n_random, extra=()):
    pool = []
    for g in range(n_gauges):
        terms, info = gauged_decomposition(w, rng, 'g%d' % g)
        pool += terms
    for _ in range(n_random):
        pool.append(random_product(w, rng, p=float(rng.choice([0.3, 0.5])), signed=bool(rng.integers(2))))
    pool += list(extra)
    seen, out = set(), []
    for t in pool:
        T = C.full_tensor(t)
        h = thash(T)
        if h in seen or not np.any(T):
            continue
        seen.add(h)
        t['hash'] = h
        out.append(t)
    return out


def score_candidates(sep, Fls, witnesses, escapes, rng, max_escapes=300):
    """breaks: witness pairs (F,H) with <F (x) H, T> != 0.
    kills: escape probes P that stop escaping once T is added (float test: the new row's
    component orthogonal to K(P) is parallel to iota's residual).  close: mean cos^2 of that angle."""
    n = sep.n
    iota = sep.iota.astype(float)
    Wf = np.array([w_['F'].ravel() for w_ in witnesses], float)
    Wh = np.array([w_['H'].ravel() for w_ in witnesses], float)
    pair = np.einsum('kp,cpq,kq->ck', Wf, Fls, Wh)
    breaks = np.abs(pair) > 0.5
    if len(escapes) > max_escapes:
        escapes = [escapes[i] for i in rng.choice(len(escapes), max_escapes, replace=False)]
    kills = np.zeros(len(Fls), np.int64)
    close = np.zeros(len(Fls))
    for fam, side, p in escapes:
        K = sep.K_exact(p, side).astype(float)
        if K.shape[0]:
            u, sv, vh = np.linalg.svd(K, full_matrices=False)
            Q = vh[sv > max(sv[0], 1e-300) * 1e-9]
        else:
            Q = np.zeros((0, n))
        rho = iota - Q.T @ (Q @ iota)
        rn = np.linalg.norm(rho)
        if rn < 1e-6:
            continue
        pf = np.asarray(p, float)
        V = np.einsum('p,cpq->cq', pf, Fls) if side == 'F' else np.einsum('cpq,q->cp', Fls, pf)
        Vp = V - (V @ Q.T) @ Q
        vn = np.linalg.norm(Vp, axis=1)
        cos2 = np.where(vn > 1e-9, (Vp @ rho) ** 2 / (np.maximum(vn, 1e-300) ** 2 * rn ** 2), 0.0)
        kills += (cos2 > 1 - 1e-9)
        close += cos2
    close /= max(1, len(escapes))
    return dict(breaks=breaks, pair=pair, kills=kills, close=close, n_escapes_scored=len(escapes))
