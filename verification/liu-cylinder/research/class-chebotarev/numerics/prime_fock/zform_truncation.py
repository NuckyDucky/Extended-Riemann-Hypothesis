"""Part-count truncation of Borcherds' Z-form, rank-1 lattices L = sqrt(g) Z.
X_r = Z-form(weight N) cap span(monomials with <= r Heisenberg factors).  Report det of the pairing on X_r.
If det = g^(something) only (no n or m! factors), labels with <= K sqrt(h) parts have O(w)-bit denominators."""
import itertools, sys
from fractions import Fraction
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from zform_gram import schur, mul, pair

def zform_rows(g, N):
    def parts(rem, maxk):
        if rem == 0: yield []; return
        for k in range(min(rem, maxk), 0, -1):
            for rest in parts(rem - k, k): yield [k] + rest
    gens = []
    for ks in parts(N, N):
        for cs in itertools.product(*[range(1, k + 1) for k in ks]):
            v = {(): Fraction(1)}
            for k, c in zip(ks, cs): v = mul(v, schur(k, [c], 1))
            if v: gens.append(v)
    monos = sorted({m for v in gens for m in v}, key=lambda m: (len(m), m))
    den = 1
    for v in gens:
        for c in v.values(): den = sp.ilcm(den, c.denominator)
    M = sp.Matrix([[int(v.get(m, 0) * den) for m in monos] for v in gens])
    Hn = hermite_normal_form(M.T).T
    rows = [list(Hn.row(i)) for i in range(Hn.rows) if any(Hn.row(i))]
    return monos, den, rows

def det_on_Xr(g, N, r):
    monos, den, rows = zform_rows(g, N)
    G = [[g]]
    vecs = [{monos[j]: Fraction(int(row[j]), den) for j in range(len(monos)) if row[j]} for row in rows]
    bad = [j for j, m in enumerate(monos) if len(m) > r]
    if bad:
        A = sp.Matrix([[row[j] for j in bad] for row in rows])
        K = A.T.nullspace()
        if not K: return 0, None
        # saturated integer basis of {x in Z^n : x^T A = 0}
        Kr = sp.Matrix.hstack(*K).T
        import functools
        Kr = Kr * functools.reduce(sp.ilcm, [e.q for e in Kr if e != 0], 1)
        Kr = Kr.applyfunc(int)
        # saturation via HNF of the lattice Z^n cap QKr: compute via (Kr) -> smith; use iterative gcd removal
        X = [list(Kr.row(i)) for i in range(Kr.rows)]
        X = saturate(X)
        combos = [{m: sum(Fraction(x[i]) * vecs[i].get(m, 0) for i in range(len(vecs))) for m in monos} for x in X]
        combos = [{m: c for m, c in v.items() if c} for v in combos]
    else:
        combos = vecs
    Gram = sp.Matrix([[sum(cu * cv * pair(mu, mv, G) for mu, cu in u.items() for mv, cv in v.items()) for v in combos] for u in combos])
    return len(combos), sp.factorint(abs(Gram.det())) if Gram.det() != 0 else 0

def saturate(X):
    """Return a basis of (Q-span of X) cap Z^n."""
    M = sp.Matrix(X)
    k, n = M.shape
    while True:
        minors_gcd = 0
        for cols in itertools.combinations(range(n), k):
            minors_gcd = sp.igcd(minors_gcd, M[:, list(cols)].det())
            if minors_gcd == 1: return [list(M.row(i)) for i in range(k)]
        # find a prime p dividing all minors, and a combination divisible by p
        p = sp.factorint(minors_gcd)
        p = min(p)
        Mp = M.applyfunc(lambda x: x % p)
        ns = Mp.T.nullspace(iszerofunc=lambda x: x % p == 0)
        # mod-p left kernel by brute force for small k
        found = False
        for coeffs in itertools.product(range(p), repeat=k):
            if not any(coeffs): continue
            v = sum((coeffs[i] * M.row(i) for i in range(k)), sp.zeros(1, n))
            if all(x % p == 0 for x in v):
                i0 = max(i for i in range(k) if coeffs[i])
                M[i0, :] = v / p
                found = True; break
        if not found: return [list(M.row(i)) for i in range(k)]

if __name__ == "__main__":
    for g in (1, 2, 5):
        for N in range(2, 6):
            line = []
            for r in range(1, N + 1):
                dim, f = det_on_Xr(g, N, r)
                line.append(f"r<={r}: dim {dim}, det {f}")
            print(f"g={g} weight {N}: " + " | ".join(line))
