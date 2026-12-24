"""SAT/XOR encoding: is the crossing X_w(a,b,c,d) = [a=c][b=d] (a,b,c,d in [2^w]) a sum of r
four-cycle terms over F2, for a fixed multiset of term types (u,v), u+v = w?

Term(a,b,c,d) = sum_{i,k<2^u, x,y<2^v} A_a(i,y) B_b(i,x) C_c(k,x) D_d(k,y)
  bond i: sites 1-2, k: sites 3-4 (size 2^u);  x: sites 2-3, y: sites 4-1 (size 2^v).
Types with u+v < w embed in u+v = w by zero padding, so only u+v = w is searched.

Encoding (exact, no relaxation):
  (w,0): Term = M(a,b) M'(c,d) with M, M' arbitrary N x N (rank <= 2^w = N is no constraint).
  (0,w): Term = P(b,c) Q(d,a), same.
  (u,v), u >= v >= 1: faces A,B,C,D; aux L[a,y,b,x] = XOR_i A B, R[c,x,d,y] = XOR_k C D;
         Term = XOR_{x,y} L[a,y,b,x] & R[c,x,d,y].
  (u,v), 1 <= u < v: aux L'[b,i,c,k] = XOR_x B C, R'[d,k,a,i] = XOR_y D A;
         Term = XOR_{i,k} L'[b,i,c,k] & R'[d,k,a,i].
  Each entry: XOR over all terms = X(a,b,c,d)  (native XOR clause).

Symmetry breaking (each is a canonical form under a group that preserves X and the type mix;
applied in an order where later group elements never move earlier-normalized data):
  1. Global gauge (g on leg 1, g^{-T} on leg 3), (h on leg 2, h^{-T} on leg 4), g,h in GL_N(F2).
     Anchor = first (w,0) term: M_1 = I_rho (+) 0 (rho free: diagonal, non-increasing).
     Else first (0,w) term: P_1 = I_rho (+) 0 (h on b, g on c).
     Else first mixed term: A_1 ([a] x [(i,y)]) in RREF via g, B_1 ([b] x [(i,x)]) in RREF via h.
  2. Internal bond gauges of each mixed term (GL on a bond acts on the two faces it joins):
     non-anchor, u >= v: i-gauge puts A in RCEF (A as [(a,y)] x [i]), k-gauge puts D in RCEF
     ([(d,y)] x [k]), then x-gauge puts C in RCEF ([(c,k)] x [x]).  (x moves B,C only.)
     non-anchor, u < v: y-gauge puts A in RCEF ([(a,i)] x [y]), x-gauge puts B in RCEF
     ([(b,i)] x [x]; x moves B,C), then k-gauge puts D in RCEF ([(d,y)] x [k]; k moves C,D).
     anchor mixed term: only the k-gauge, on C_1 ([(c,x)] x [k]) (i,x,y would move A_1/B_1).
  3. Terms of equal type other than the anchor are interchangeable: lex order on a canonical face.
"""
import itertools


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []
        self.xors = []  # (list of vars, rhs bool)

    def new(self):
        self.nv += 1
        return self.nv

    def AND(self, x, y):
        # literals are ints (positive vars only here) or Python bools
        if x is False or y is False:
            return False
        if x is True:
            return y
        if y is True:
            return x
        g = self.new()
        self.clauses += [[-g, x], [-g, y], [g, -x, -y]]
        return g

    def XOR(self, lits, rhs):
        vs = []
        for l in lits:
            if l is True:
                rhs = not rhs
            elif l is False:
                pass
            else:
                vs.append(l)
        # cancel duplicates
        cnt = {}
        for v in vs:
            cnt[v] = cnt.get(v, 0) ^ 1
        vs = [v for v, c in cnt.items() if c]
        if not vs:
            if rhs:
                self.clauses.append([])  # contradiction
            return
        self.xors.append((vs, bool(rhs)))

    def XORdef(self, lits):
        """return a literal equal to XOR(lits)"""
        lits2 = [l for l in lits if l is not False]
        par = False
        vs = []
        for l in lits2:
            if l is True:
                par = not par
            else:
                vs.append(l)
        if not vs:
            return par
        if len(vs) == 1 and not par:
            return vs[0]
        z = self.new()
        self.XOR(vs + [z], par)  # XOR(vs) ^ z = par  => z = XOR(vs) ^ par
        return z


def rref_rows(cnf, Mat):
    """Mat: list of rows (each list of literals, all vars). Constrain Mat to reduced row echelon form."""
    n = len(Mat)
    m = len(Mat[0])
    Z = [[None] * (m + 1) for _ in range(n)]
    lead = [[None] * m for _ in range(n)]
    for r in range(n):
        Z[r][0] = True
        for j in range(m):
            # Z[r][j+1] <-> Z[r][j] & ~Mat[r][j]
            z = cnf.new()
            prev = Z[r][j]
            x = Mat[r][j]
            if prev is True:
                cnf.clauses += [[-z, -x], [z, x]]
            else:
                cnf.clauses += [[-z, prev], [-z, -x], [z, -prev, x]]
            Z[r][j + 1] = z
            # lead[r][j] <-> Z[r][j] & x
            if prev is True:
                lead[r][j] = x
            else:
                l = cnf.new()
                cnf.clauses += [[-l, prev], [-l, x], [l, -prev, -x]]
                lead[r][j] = l
    for r in range(n - 1):
        # zero rows at bottom
        cnf.clauses.append([-Z[r][m], Z[r + 1][m]])
        for j in range(m):
            # pivot strictly increasing: lead[r][j] -> row r+1 zero on columns 0..j
            cnf.clauses.append([-lead[r][j], Z[r + 1][j + 1]])
    for r in range(n):
        for j in range(m):
            for r2 in range(r):
                cnf.clauses.append([-lead[r][j], -Mat[r2][j]])


def rcef_cols(cnf, Mat):
    """Mat: m x n (rows x cols); reduced column echelon form under right GL_n = RREF of transpose."""
    T = [list(col) for col in zip(*Mat)]
    rref_rows(cnf, T)


def lex_leq(cnf, u, w):
    """u <=_lex w (bit vectors of literals, vars)."""
    e = True
    for j in range(len(u)):
        uj, wj = u[j], w[j]
        if e is True:
            cnf.clauses.append([-uj, wj])
        else:
            cnf.clauses.append([-e, -uj, wj])
        if j == len(u) - 1:
            break
        e2 = cnf.new()
        if e is True:
            cnf.clauses += [[-uj, -wj, e2], [uj, wj, e2]]
        else:
            cnf.clauses += [[-e, -uj, -wj, e2], [-e, uj, wj, e2]]
        e = e2


def build(w, types, sym=True, fixed=None, rho=None, target=None, hfix=None, kerK=None):
    """types: list of (u,v) with u+v = w.  fixed: optional dict term_index -> numeric faces to pin.
    Returns cnf, terms (variable structures)."""
    N = 2 ** w
    cnf = CNF()
    terms = []
    # choose anchor
    anchor = None
    if sym and target is None:  # global gauge only preserves X itself
        for t, (u, v) in enumerate(types):
            if v == 0:
                anchor = t
                break
        if anchor is None:
            for t, (u, v) in enumerate(types):
                if u == 0:
                    anchor = t
                    break
        if anchor is None:
            anchor = 0
    for t, (u, v) in enumerate(types):
        U, V = 2 ** u, 2 ** v
        if v == 0 or u == 0:
            M = [[cnf.new() for _ in range(N)] for _ in range(N)]
            M2 = [[cnf.new() for _ in range(N)] for _ in range(N)]
            terms.append(dict(kind='H' if v == 0 else 'V', u=u, v=v, M=M, M2=M2))
        else:
            A = [[[cnf.new() for _ in range(V)] for _ in range(U)] for _ in range(N)]  # A[a][i][y]
            B = [[[cnf.new() for _ in range(V)] for _ in range(U)] for _ in range(N)]  # B[b][i][x]
            C = [[[cnf.new() for _ in range(V)] for _ in range(U)] for _ in range(N)]  # C[c][k][x]
            D = [[[cnf.new() for _ in range(V)] for _ in range(U)] for _ in range(N)]  # D[d][k][y]
            terms.append(dict(kind='X', u=u, v=v, A=A, B=B, C=C, D=D))
    # pin fixed numeric values (for partial positive controls)
    if fixed:
        for t, val in fixed.items():
            T = terms[t]
            keys = ['M', 'M2'] if T['kind'] in 'HV' else ['A', 'B', 'C', 'D']
            for key in keys:
                arr = T[key]
                num = val[key]
                for idx in itertools.product(*[range(s) for s in _shape(arr)]):
                    var = _get(arr, idx)
                    cnf.clauses.append([var if _get(num, idx) else -var])
    # symmetry breaking
    if sym:
        T = terms[anchor] if anchor is not None else None
        if T is None:
            pass
        elif T['kind'] in 'HV':
            M = T['M']
            for a in range(N):
                for b in range(N):
                    if a != b:
                        cnf.clauses.append([-M[a][b]])
            for a in range(N - 1):
                cnf.clauses.append([-M[a + 1][a + 1], M[a][a]])
            if rho is not None:  # cube-and-conquer split on the anchor rank
                for a in range(N):
                    cnf.clauses.append([M[a][a]] if a < rho else [-M[a][a]])
        else:
            u, v = T['u'], T['v']
            U, V = 2 ** u, 2 ** v
            A, B, C = T['A'], T['B'], T['C']
            rref_rows(cnf, [[A[a][i][y] for i in range(U) for y in range(V)] for a in range(N)])
            rref_rows(cnf, [[B[b][i][x] for i in range(U) for x in range(V)] for b in range(N)])
            rcef_cols(cnf, [[C[c][k][x] for k in range(U)] for c in range(N) for x in range(V)])
        rref_term = None
        if hfix is not None:
            # pin the anchor H term to a class representative (entries None stay free)
            T0 = terms[anchor]
            assert T0['kind'] == 'H'
            for key in ('M', 'M2'):
                for a_ in range(N):
                    for b_ in range(N):
                        val = hfix[key][a_][b_]
                        if val is not None:
                            cnf.clauses.append([T0[key][a_][b_]] if val else [-T0[key][a_][b_]])
            if hfix.get('rref_first_mixed'):
                # residual gauge (g, g^{-T}) is all of GL_N when M = M' = I: RREF of the first mixed term's A face
                for t, T in enumerate(terms):
                    if T['kind'] == 'X' and t != anchor:
                        rref_term = t
                        U_, V_ = 2 ** T['u'], 2 ** T['v']
                        rref_rows(cnf, [[T['A'][a_][i_][y_] for i_ in range(U_) for y_ in range(V_)] for a_ in range(N)])
                        # only the k-gauge (moves C, D; not A) on this term
                        rcef_cols(cnf, [[T['D'][d_][k_][y_] for k_ in range(U_)] for d_ in range(N) for y_ in range(V_)])
                        break
        for t, T in enumerate(terms):
            if t == anchor or t == rref_term or T['kind'] != 'X' or (fixed and t in fixed):
                continue
            u, v = T['u'], T['v']
            U, V = 2 ** u, 2 ** v
            A, B, C, D = T['A'], T['B'], T['C'], T['D']
            if u >= v:
                # i-gauge -> A, then k-gauge -> D, then x-gauge -> C   (x moves B,C only)
                rcef_cols(cnf, [[A[a][i][y] for i in range(U)] for a in range(N) for y in range(V)])
                rcef_cols(cnf, [[D[d][k][y] for k in range(U)] for d in range(N) for y in range(V)])
                rcef_cols(cnf, [[C[c][k][x] for x in range(V)] for c in range(N) for k in range(U)])
            else:
                # y-gauge -> A, then x-gauge -> B (moves B,C), then k-gauge -> D (moves C,D)
                rcef_cols(cnf, [[A[a][i][y] for y in range(V)] for a in range(N) for i in range(U)])
                rcef_cols(cnf, [[B[b][i][x] for x in range(V)] for b in range(N) for i in range(U)])
                rcef_cols(cnf, [[D[d][k][y] for k in range(U)] for d in range(N) for y in range(V)])
        # lex order among interchangeable terms (excluding anchor)
        groups = {}
        for t, ty in enumerate(types):
            if t != anchor and t != rref_term and not (fixed and t in fixed):
                groups.setdefault(tuple(ty), []).append(t)
        for ty, ts in groups.items():
            for t1, t2 in zip(ts, ts[1:]):
                f1, f2 = _canon_vec(terms[t1]), _canon_vec(terms[t2])
                lex_leq(cnf, f1, f2)
    # aux half-contractions and entries
    contrib = {}
    for t, T in enumerate(terms):
        u, v = T['u'], T['v']
        U, V = 2 ** u, 2 ** v
        if T['kind'] == 'H':
            M, M2 = T['M'], T['M2']
            T['entry'] = lambda a, b, c, d, M=M, M2=M2: [cnf.AND(M[a][b], M2[c][d])]
        elif T['kind'] == 'V':
            P, Q = T['M'], T['M2']
            T['entry'] = lambda a, b, c, d, P=P, Q=Q: [cnf.AND(P[b][c], Q[d][a])]
        else:
            A, B, C, D = T['A'], T['B'], T['C'], T['D']
            if u >= v:
                L = {}
                R = {}
                for a in range(N):
                    for y in range(V):
                        for b in range(N):
                            for x in range(V):
                                L[a, y, b, x] = cnf.XORdef([cnf.AND(A[a][i][y], B[b][i][x]) for i in range(U)])
                for c in range(N):
                    for x in range(V):
                        for d in range(N):
                            for y in range(V):
                                R[c, x, d, y] = cnf.XORdef([cnf.AND(C[c][k][x], D[d][k][y]) for k in range(U)])
                T['entry'] = lambda a, b, c, d, L=L, R=R, V=V: [cnf.AND(L[a, y, b, x], R[c, x, d, y])
                                                                 for x in range(V) for y in range(V)]
            else:
                L = {}
                R = {}
                for b in range(N):
                    for i in range(U):
                        for c in range(N):
                            for k in range(U):
                                L[b, i, c, k] = cnf.XORdef([cnf.AND(B[b][i][x], C[c][k][x]) for x in range(V)])
                for d in range(N):
                    for k in range(U):
                        for a in range(N):
                            for i in range(U):
                                R[d, k, a, i] = cnf.XORdef([cnf.AND(D[d][k][y], A[a][i][y]) for y in range(V)])
                T['entry'] = lambda a, b, c, d, L=L, R=R, U=U: [cnf.AND(L[b, i, c, k], R[d, k, a, i])
                                                                 for i in range(U) for k in range(U)]
    if kerK is not None:
        # tight case (rank(X - H_anchor) = remaining 14|23 budget): K = ker(X - H) lies in the kernel of
        # every remaining term's 14|23 map.  V term: <P, V> = 0; mixed term: phi_ik(V) = sum_x b_ix^T V c_kx = 0.
        for t, T in enumerate(terms):
            if t == anchor:
                continue
            if T['kind'] == 'V':
                for Vm in kerK:
                    cnf.XOR([T['M'][b_][c_] for b_ in range(N) for c_ in range(N) if Vm[b_][c_]], False)
            elif T['kind'] == 'X':
                U_, V_ = 2 ** T['u'], 2 ** T['v']
                for i_ in range(U_):
                    for k_ in range(U_):
                        Phi = {}
                        for b_ in range(N):
                            for c_ in range(N):
                                Phi[b_, c_] = cnf.XORdef([cnf.AND(T['B'][b_][i_][x_], T['C'][c_][k_][x_]) for x_ in range(V_)])
                        for Vm in kerK:
                            cnf.XOR([Phi[b_, c_] for b_ in range(N) for c_ in range(N) if Vm[b_][c_]], False)
            else:
                raise ValueError('kerK with extra H terms not implemented')
    for a, b, c, d in itertools.product(range(N), repeat=4):
        lits = []
        for T in terms:
            lits += T['entry'](a, b, c, d)
        cnf.XOR(lits, (a == c and b == d) if target is None else bool(target[a][b][c][d]))
    return cnf, terms


def _shape(arr):
    s = []
    while isinstance(arr, list):
        s.append(len(arr))
        arr = arr[0]
    return s


def _get(arr, idx):
    for i in idx:
        arr = arr[i]
    return arr


def _canon_vec(T):
    if T['kind'] in 'HV':
        return [x for row in T['M'] for x in row]
    A = T['A']
    return [x for a in A for row in a for x in row]


def extract(model_set, terms, w):
    """model_set: set of true vars.  Returns list of numeric face dicts (faces A,B,C,D as nested lists)."""
    N = 2 ** w
    out = []
    val = lambda l: (l in model_set) if not isinstance(l, bool) else l
    for T in terms:
        u, v = T['u'], T['v']
        U, V = 2 ** u, 2 ** v
        if T['kind'] == 'H':
            M = [[int(val(T['M'][a][b])) for b in range(N)] for a in range(N)]
            M2 = [[int(val(T['M2'][c][d])) for d in range(N)] for c in range(N)]
            # faces: A_a(i) = M[a][i], B_b(i) = [b=i], C_c(k) = M2[c][k], D_d(k) = [d=k]   (V = 1)
            A = [[[M[a][i]] for i in range(N)] for a in range(N)]
            B = [[[int(b == i)] for i in range(N)] for b in range(N)]
            C = [[[M2[c][k]] for k in range(N)] for c in range(N)]
            D = [[[int(d == k)] for k in range(N)] for d in range(N)]
            out.append(dict(u=u, v=v, A=A, B=B, C=C, D=D))
        elif T['kind'] == 'V':
            P = [[int(val(T['M'][b][c])) for c in range(N)] for b in range(N)]
            Q = [[int(val(T['M2'][d][a])) for a in range(N)] for d in range(N)]
            # U = 1: B_b(x) = P[b][x], C_c(x) = [c=x], D_d(y) = Q[d][y], A_a(y) = [a=y]
            A = [[[int(a == y) for y in range(N)]] for a in range(N)]
            B = [[[P[b][x] for x in range(N)]] for b in range(N)]
            C = [[[int(c == x) for x in range(N)]] for c in range(N)]
            D = [[[Q[d][y] for y in range(N)]] for d in range(N)]
            out.append(dict(u=u, v=v, A=A, B=B, C=C, D=D))
        else:
            f = lambda F: [[[int(val(F[s][i][j])) for j in range(V)] for i in range(U)] for s in range(N)]
            out.append(dict(u=u, v=v, A=f(T['A']), B=f(T['B']), C=f(T['C']), D=f(T['D'])))
    return out


def verify(faces, w, p=2):
    """Independent check by direct expansion with numpy einsum (integers, then mod p)."""
    import numpy as np
    N = 2 ** w
    tot = np.zeros((N, N, N, N), dtype=np.int64)
    for F in faces:
        A, B, C, D = (np.array(F[k], dtype=np.int64) for k in 'ABCD')
        assert A.shape == (N, 2 ** F['u'], 2 ** F['v']) and F['u'] + F['v'] <= w
        tot += np.einsum('aiy,bix,ckx,dky->abcd', A, B, C, D)
    e = np.eye(N, dtype=np.int64)
    Xw = np.einsum('ac,bd->abcd', e, e)
    return bool(((tot - Xw) % p == 0).all())
