"""Gram determinant of the invariant form on Borcherds' integral form of the Heisenberg sector of V_L.

Z-form at weight N: Z-span of products p_{k1}(a1) ... p_{kr}(ar), sum k = N, a_i in L, where
p_k(a) = coefficient of z^k in exp(sum_{n>=1} a_{-n} z^n / n).  Form: <a_{-n} u, v> = <u, a_n v>,
[a_m, b_n] = m (a,b) delta_{m+n,0}.  Unimodular at weight N  <=>  det Gram = +-1 on a Z-basis."""
import itertools, sys
from fractions import Fraction
from math import factorial
import sympy as sp

def add(d, k, v):
    d[k] = d.get(k, 0) + v
    if d[k] == 0: del d[k]

def mul(A, B):
    out = {}
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            add(out, tuple(sorted(m1 + m2)), c1 * c2)
    return out

def schur(k, a, d):
    """p_k(a) as dict: monomial = sorted tuple of (n, basis j); a = integer coefficient vector."""
    # exp(sum_n a_{-n} z^n/n), a_{-n} = sum_j a_j e_{j,-n}
    total = {(): Fraction(1)}
    # expand via partitions of k into parts n with multiplicities
    res = {}
    def parts(rem, maxn):
        if rem == 0: yield []; return
        for n in range(min(rem, maxn), 0, -1):
            for rest in parts(rem - n, n): yield [n] + rest
    for lam in parts(k, k):
        from collections import Counter
        cnt = Counter(lam)
        coeff = Fraction(1)
        term = {(): Fraction(1)}
        for n, m in cnt.items():
            coeff /= Fraction(n) ** m * factorial(m)
            gen = {((n, j),): Fraction(a[j]) for j in range(d) if a[j] != 0}
            for _ in range(m): term = mul(term, gen)
        for mono, c in term.items(): add(res, mono, c * coeff)
    return res

def pair(m1, m2, G):
    """<m1, m2> for monomials (Wick matchings within each mode n)."""
    from collections import defaultdict
    g1, g2 = defaultdict(list), defaultdict(list)
    for n, j in m1: g1[n].append(j)
    for n, j in m2: g2[n].append(j)
    if sorted(g1) != sorted(g2): return 0
    tot = 1
    for n in g1:
        x, y = g1[n], g2[n]
        if len(x) != len(y): return 0
        s = 0
        for perm in itertools.permutations(range(len(y))):
            p = 1
            for i, pi in enumerate(perm): p *= n * G[x[i]][y[pi]]
            s += p
        tot *= s
    return tot

def zform_det(G, N):
    d = len(G)
    box = list(itertools.product(range(0, N + 1), repeat=d))
    def comps(rem, maxk):
        if rem == 0: yield []; return
        for k in range(min(rem, maxk), 0, -1):
            for rest in comps(rem - k, k): yield [k] + rest
    gens = []
    for ks in comps(N, N):
        for alphas in itertools.product(box, repeat=len(ks)):
            v = {(): Fraction(1)}
            for k, a in zip(ks, alphas): v = mul(v, schur(k, a, d))
            if v: gens.append(v)
    monos = sorted({m for v in gens for m in v})
    den = 1
    for v in gens:
        for c in v.values(): den = sp.ilcm(den, c.denominator)
    M = sp.Matrix([[int(v.get(m, 0) * den) for m in monos] for v in gens])
    H = M.T.rref(pivots=True)  # just for rank
    rank = len(H[1])
    # Z-basis via Hermite normal form of the row lattice
    from sympy.matrices.normalforms import hermite_normal_form
    Hn = hermite_normal_form(M.T).T   # columns -> rows basis
    rows = [Hn.row(i) for i in range(Hn.rows) if any(Hn.row(i))]
    basis = [{monos[j]: Fraction(int(r[j]), den) for j in range(len(monos)) if r[j] != 0} for r in rows]
    Gram = sp.Matrix([[sum(cu * cv * pair(mu, mv, G) for mu, cu in u.items() for mv, cv in v.items())
                       for v in basis] for u in basis])
    return len(monos), len(basis), sp.nsimplify(Gram.det())

if __name__ == "__main__":
    lattices = {"Z (odd, det 1)": [[1]], "sqrt2 Z = A1 (det 2)": [[2]], "Q(sqrt5) trace (det 5)": [[2, 1], [1, 3]]}
    for name, G in lattices.items():
        maxN = 4 if len(G) == 1 else 3
        for N in range(1, maxN + 1):
            nm, nb, det = zform_det(G, N)
            print(f"{name:24s} weight {N}: dim {nm}, Z-basis {nb}, det Gram = {det}")
