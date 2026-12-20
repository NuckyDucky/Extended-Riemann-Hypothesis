# Shifted Hankel minors on Lean 4.37

[How slowly can I increase coefficient height?](AdaptiveHeight.md) gives
the exact quaternion reading of a coefficient box, two growth rates and
the joint test with the Newton lists and the Dottie recovery area.
For each requested height, a single sufficiently late passing box suffices.

[The common cutoff](CommonCutoff.md) gives a finite test with integer
coefficients for each number field. An off-line zero forces a fixed
integer polynomial to violate the comparison at every sufficiently late
cutoff. The same field then fails both the Newton lists and the recovery
area test. The prime estimate remains open.

[The nilpotent coefficient](NilpotentCutoff.md) measures exactly how much
the smaller of two reflected prime gaps falls below their mean. Any split
of the coefficients gives the same finite test on the full integer box.

[A uniform coefficient bound for the cubic splitting field](s3-height/README.md)
uses a 33-dimensional positive extension and outward-rounded arithmetic to
cover all boxes through $n=10^{83}$. For every later cutoff it still covers
all real rows of height at most $10^{83}$. The numerical certificate runs
outside Lean. Removing the height ceiling remains open.

[The pole and the zeros](Spectrum.md) relates the local determinant
comparison to the original zeros in [SquareOriginalZeros](SquareOriginalZeros.lean).
[SquarePoleExample](SquarePoleExample.lean) gives a separate two-atom model.

[The finite prime comparison](PrimeComparison.md) explains the remaining
upper bound in [SquarePrimeBump](SquarePrimeBump.lean). For every number
field and fixed real polynomial $p$, arbitrarily large indices $n$ must
satisfy $S_{K,2n}(p_n) \le G_K(p_n)+1$ for $p_n=p+(2X)^n$.
`statement_iff_unit_floor` proves equivalence with the all-field statement.
The upper bound is open. [SquarePrimeSigns](SquarePrimeSigns.lean)
checks both signs in the prime contributions.

[One determinant in each dimension](Leading.md) explains the arithmetic criterion and its remaining positivity question.

[A finite upper bound on each normalized set](Upper.md) gives an equivalent
formulation in [SquareUnitBound](SquareUnitBound.lean). The open assumption
in `statement_iff_bounded` is that for every number field and every starting
length $M$, there exist $N \ge M$ and a finite real $C$ such that all
$p \in \mathbb R^N$ with $Q_0(p)=1$ satisfy $Q_2(p) \le C$. The bound may
depend on the field and length. [SquareDiagonalCarry](SquareDiagonalCarry.lean)
relates the two diagonal readings to the original carry form.

The leading and finite model roots are [SquareSingle](SquareSingle.lean) and [LiuNewtonSquared](LiuNewtonSquared.lean).
The latter checks a finite squared-node model, including unit minors.
The [scope manifest](../../../lean437/scopes/hankel.json) lists the roots and source files.
The group uses the existing proof of
`FieldTarget.PaintBlock.entire_solution` in [LiuEntireField](../LiuEntireField.lean).

[The window comparison](Windows.md) follows the roots [SquareCarryRaw](SquareCarryRaw.lean)
and [CylinderRankSigned](CylinderRankSigned.lean). The signed comparison is
equivalent to the cofinal window condition for Galois fields. Proving
the required bound remains open.

[The parity enclosure](Parity.md) uses [CylinderRankOnePrice](CylinderRankOnePrice.lean)
to reduce the window comparison to one selected set of cells per window.
The required growth estimate on that set remains open.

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
