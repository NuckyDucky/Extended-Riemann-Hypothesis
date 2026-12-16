# Shifted Hankel minors on Lean 4.37

[One determinant in each dimension](Leading.md) explains the arithmetic criterion and its remaining positivity question.

The leading and finite model roots are [SquareSingle](SquareSingle.lean) and [LiuNewtonSquared](LiuNewtonSquared.lean).
The latter checks a finite squared-node model, including unit minors.
The group contains 43 Square, 10 CylinderRank and 16 Newton files and the eight motion
and reversal prerequisites. It uses the existing proof of
`FieldTarget.PaintBlock.entire_solution` in [LiuEntireField](../LiuEntireField.lean).

[The window comparison](Windows.md) follows the roots [SquareCarryRaw](SquareCarryRaw.lean)
and [CylinderRankSigned](CylinderRankSigned.lean). The signed comparison is
equivalent to the cofinal window condition for Galois fields. Proving
the required bound remains open.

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

[SquareSpectrum](SquareSpectrum.lean) gives the field trace `powers`
and the filtered series `Q_series`. [SquarePairSum](SquarePairSum.lean)
sums over ordered pairs in `minor_series` to obtain twice the minor.
These identities require no zero-location assumption. In
[SquareConverse](SquareConverse.lean), `field_iff_minors` and
`statement_iff_difference` establish both directions for the field
condition and the all-field Liu determinant condition respectively.
The equivalences leave determinant positivity open.

The additional roots [LiuPaintDirection](LiuPaintDirection.lean) and
[LiuPaintSpire](LiuPaintSpire.lean) cover the three directional derivatives
and a local return through [LiuPaintParabolic](LiuPaintParabolic.lean).
The existing Lake mapping supplies [SuperZeta.Dottie](../../../../lean-ideal73/SuperZeta/Dottie.lean).
At an assumed right-strip zero, `field_spire` realizes the Dottie return
with an analytic weight chosen for that zero. The argument gives no
common weight or area bound across a box.

From the repository root, run
`python3 verification/lean437/check.py hankel --plan` to inspect
the closure. The revision workflow runs the default kernel replay on
changes to this group. Register additional standalone sources in
[the scope](../../../lean437/scopes/hankel.json) and update its roots
so that each source is reachable.
