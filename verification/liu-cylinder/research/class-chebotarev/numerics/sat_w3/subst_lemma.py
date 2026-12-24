"""Substitution-method necessary condition for X_w = sum of four-cycle terms (any field).  Hand lemma, NOT a solver result.

Flatten across {14}|{23}: rows (a,d), columns (b,c).  X acts on N x N matrices V(b,c) as V -> V^T.
Term maps (for an input V = p q^T, p indexed by b, q by c):
  H (w,0):  V -> M V M'                 output (M p)(M'^T q)^T: row space (vectors in d) = span(M'^T q)
  V (0,w):  V -> <P,V> Q^T              output in the fixed line span(Q^T)
  (u,v), u >= v ("A-type"): rows of the output lie in span_{x,y} u_{x,y}(q),
        u_{x,y}(q) = sum_k gamma_{k,x}(q) D_.(k,y),  gamma(q)_{k,x} = sum_c q_c C_c(k,x)  (2^u x 2^v)
        so over q in Q (dim m) these rows span <= 2^v * min(2^u, 2^v m) dims.
  (u,v), u < v ("B-type"): outputs lie in span{S_ik} (<= 4^u dims), S_ik(a,d) = sum_y A_a(i,y) D_d(k,y);
        over q in Q they lie in span{sum_k g_k S_ik : g in K_Q}, K_Q = sum_q colspace(gamma(q)) in F^{2^u}.
Restricting q to Q:  T(F^N (x) Q) = Q (x) F^N  must lie in  F^N (x) Z_Q + W_Q, where Z_Q collects the
row spaces of H and A-type terms and W_Q the images of V and B-type terms.  Dimension count:
      m (N - dim Z_Q) <= dim W_Q.
Optional restriction of ONE mixed term (codim 2^u*2^v - ... <= N/2 in q-space, so m <= N/2):
  A-type: require gamma(q) in F^{2^u} (x) L' (L' a line in F^{2^v}); its rows then span <= 2^v * min(2^u, m).
  B-type: require gamma(q) in L (x) F^{2^v} (L a line in F^{2^u}); its image then has dim <= 2^u.
  (For w = 3 both restrictions are preimages of a 4-dim subspace of an 8-dim space under a linear map
   F^8 -> F^8, so they hold on a subspace of dim >= 4.)
A mix is EXCLUDED if for some orientation (the mix or its u<->v mirror), restriction choice and m the
upper bound for m (N - dim Z_Q) exceeds the upper bound for dim W_Q.  (Upper bound on dim Z_Q gives a
lower bound on the left side, so the contradiction is rigorous.)"""
import json, os, math

W3 = 3; N = 8


def bounds(mix, m, restrict, w=W3):
    N = 2 ** w
    types = [(w - j, j) for j, c in enumerate(mix) for _ in range(c)]
    z = 0; wd = 0; used = False
    for (u, v) in types:
        U, V = 2 ** u, 2 ** v
        if v == 0:
            z += m                                  # H: span(M'^T q), q in Q
        elif u == 0:
            wd += 1                                 # V: fixed line
        elif u >= v:
            if restrict == 'A' and not used:
                used = True; z += V * min(U, m)
            else:
                z += V * min(U, V * m)
        else:
            if restrict == 'B' and not used:
                used = True; wd += U
            else:
                wd += U * U
    if restrict and not used:
        return None
    return min(N, z), wd


def excluded(mix, w=W3):
    N = 2 ** w
    for orient, mm in (('as-is', mix), ('mirror', tuple(reversed(mix)))):
        for restrict, mmax in ((None, N), ('A', N // 2), ('B', N // 2)):
            for m in range(1, mmax + 1):
                b = bounds(mm, m, restrict, w)
                if b is None:
                    continue
                z, wd = b
                if m * (N - z) > wd:
                    return dict(orientation=orient, restrict=restrict, m=m, lhs=m * (N - z), dimW_bound=wd)
    return None


def enumerate_7():
    out = set()
    for a in range(8):
        for b in range(8 - a):
            for c in range(8 - a - b):
                d = 7 - a - b - c
                if a + 4 * b + 16 * c + 64 * d >= 64 and 64 * a + 16 * b + 4 * c + d >= 64:
                    out.add(min((a, b, c, d), (d, c, b, a)))
    return sorted(out)


if __name__ == '__main__':
    # sanity: never excludes a known decomposition
    assert excluded((1, 1), 1) is None                 # X_1 rank 2
    assert excluded((1, 2, 1), 2) is None              # X_2, 4 terms
    assert excluded((1, 3, 3, 1), 3) is None           # tensor cube, 8 terms
    res = {}
    for mix in enumerate_7():
        e = excluded(mix)
        res[str(mix)] = e
        print(mix, 'EXCLUDED' if e else '-', e or '')
    # also the w = 2, r = 3 mixes (known infeasible from SAT) for comparison
    for mix in [(2, 0, 1), (1, 0, 2), (1, 1, 1), (0, 3, 0), (2, 1, 0), (0, 1, 2)]:
        print('w=2', mix, excluded(mix, 2))
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'subst_lemma.json'), 'w'), indent=1)
