"""Largest elementary divisor of the full-weight-space pairing on Borcherds' Z-form, rank-1 L = sqrt(g) Z.
It bounds the denominators of the inverse pairing (the B that removes the scalar)."""
from fractions import Fraction
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from zform_gram import pair
from zform_truncation import zform_rows
for g in (2, 5):
    for N in range(2, 8):
        monos, den, rows = zform_rows(g, N)
        vecs = [{monos[j]: Fraction(int(r[j]), den) for j in range(len(monos)) if r[j]} for r in rows]
        Gm = sp.Matrix([[sum(cu * cv * pair(mu, mv, [[g]]) for mu, cu in u.items() for mv, cv in v.items()) for v in vecs] for u in vecs])
        S = smith_normal_form(Gm, domain=sp.ZZ)
        d = [abs(S[i, i]) for i in range(S.rows)]
        print(f"g={g} weight {N}: dim {len(d)}, elementary divisors {d}, largest = {g}^{sp.multiplicity(g, max(d))}")
