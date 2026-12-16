# Shifted Hankel minors on Lean 4.37

The two roots are [SquareInfinite](SquareInfinite.lean) and [LiuNewtonSquared](LiuNewtonSquared.lean).
The latter checks a finite squared-node model, including unit minors.
The group contains the 25 Square and 16 Newton files and the five motion
and reversal prerequisites. It uses the existing proof of
`FieldTarget.PaintBlock.entire_solution` in [LiuEntireField](../LiuEntireField.lean).

In [SquareAdjacent](SquareAdjacent.lean), `Minors a b` requires that for
every length and real coefficient vector there exists a shift m with
Q(m) Q(m+2) >= Q(m+1)^2. The shift can depend on the vector.
In the namespace `FieldTarget.NewtonReview.SquareTest`, `exactDet`
identifies the determinant for the scaled Liu differences with
a^6 times the minor at shift t+2. At a = 9/4 and b = atTwo K,
`field_anchor` proves DedekindZetaRH K assuming Minors and a zero
of D K with negative real part. `infinite_anchor` replaces that
zero hypothesis by infinitely many distinct zeros of D K.
In [SquareInfinite](SquareInfinite.lean), `infinite_D` proves this
infinitude unconditionally for every number field. The only remaining
hypothesis in `statement_of_minors_only` is the arithmetic minor condition
for every field. `statement_of_difference` uses its equivalent formulation
with the two-row determinant of scaled Liu differences.

From the repository root, run
`python3 verification/lean437/check.py hankel --plan` to inspect
the closure. The revision workflow runs the default kernel replay on
changes to this group. Register additional standalone sources in
[the scope](../../../lean437/scopes/hankel.json) and update its roots
so that each source is reachable.
