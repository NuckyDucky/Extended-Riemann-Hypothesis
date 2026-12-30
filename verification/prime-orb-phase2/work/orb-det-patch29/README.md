# Oriented area from actual readings

All new declarations are in `PrimeOrb.Triangle.Minor`. The main application takes w≥3 and w+2 legal binary signed columns. The `Area t j` proposition uses exactly two height-33 integer masks with the **same** omitted j and nonzero oriented area on that column and the target. `separates` uses the existing rigidity theorem to give a height-73 separator.

## Test for any omitted column

The most general local test is in [PrimeOrbMinorLocal29.lean](PrimeOrbMinorLocal29.lean). Choose at most twelve distinct off-diagonal points. Restrict each actual reading column to these points. If removing j decreases the rational rank, [area_dozen](PrimeOrbMinorLocal29.lean#L194) proves nonzero oriented area for j. The precise hypothesis in Lean says that the restricted jth vector lies outside the rational span of the others. **Every column may be nonzero at every one of the chosen points.** The other columns may be dependent. [local_area](PrimeOrbMinorLocal29.lean#L158) allows any number of off-diagonal points when the other columns have restricted rank at most eleven.

Conversely, failure of height-33 separation forces one exact rational fit of the target on each set of at most twelve distinct observations, including diagonal points, by [dozen](PrimeOrbMinorLocal29.lean#L142). The coefficients can vary with the chosen set. [rank_eleven](PrimeOrbMinorLocal29.lean#L117) gives the fit on an arbitrarily large set where the columns have restricted rank at most eleven.

The underlying [witness](PrimeOrbMinorLocal29.lean#L24) lemma applies to arbitrary integral data Y and B on any finite set X. Suppose |Y(x)| + ∑ⱼ |Bⱼ(x)| ≤ 2^d at every observation and d times the rational column rank of B is at most 33w. Whenever Y lies outside that span, a height-33 integer vector kills all Bⱼ and sees Y. The proof selects a basis from B, appends Y, finds an invertible sample and lifts a cofactor vector. Extension to dependent columns costs no extra bits. [local_exact](PrimeOrbMinorLocal29.lean#L95) also permits dividing the original restricted readings by any exact integral column factors before applying this result.

## Shared off-diagonal readings

The `area` theorem in `PrimeOrbMinor29.lean` uses a square block A. Its rows index selected original columns and its columns index distinct off-diagonal observations. All original columns outside this selection must vanish at these observations. The readings in the selection may be dᵢ Aᵢₖ, for arbitrary integral factors dᵢ. Require det A ≠ 0, dⱼ ≠ 0 for the omitted index and, for every k,

\[
\prod_{l\ne k}\sum_i |A_{il}|\le 2^{33w}.
\]

The cofactor vector solving A f = det(A) eⱼ is integral. Its kth component satisfies exactly this product bound by determinant expansion. Embedded at the observation points, f kills the target and every other column and sees the jth with value dⱼ det A. The existing one-column deletion theorem produces a second mask g seeing the target. Their determinant is dⱼ det A times the nonzero target pairing of g.

The `twelve` corollary uses the actual readings without normalization. Any closed nonsingular block of size at most twelve works because an observation has absolute sum at most 2^(3w) and a cofactor uses at most eleven of them. Each point may hit every column in the block.

## Exact expansion alternative

In `PrimeOrbMinorExact29.lean`, `Exact t` means target membership in the rational span of the actual columns. For independent original columns with the target outside this span, `sample` extracts an invertible square sample of w+3 observations for the augmented family. If the product bound holds on all such samples, `dual` gives a height-33 separator and oriented area for **every** j. Its proof uses two columns of the adjugate of the same sample. If the original columns are dependent, the contrapositive of `independent` already gives a height-33 separator.

* `small_iff` proves failure of height-33 separation equivalent to exact expansion for 3 ≤ w ≤ 12. The cost calculation uses (2w+4)(w+2) ≤ 33w.
* `mass_iff` gives the same equivalence at every w≥3 when the sum of absolute readings at each observation, including the target, is at most 2^19. The general bound `small_mass` permits 2^d when d(w+2) ≤ 33w.
* `exact_excludes` shows an exact expansion rules out separation at every height.

These implications leave existence or exclusion of exact expansions undecided. They do not establish a universal width theorem.

## Inputs

The root import is the loaded `PrimeOrbTriangleCore29` pin in `TrianglePin.json`. The other two modules use the individual checked objects and libraries in `MinorInputs.json` and `MinorExactInputs.json` in order. The only added Mathlib imports are `Mathlib.LinearAlgebra.Matrix.Adjugate` and `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`. All checks use `L37/Check-SharedLean.ps1` and Lean 4.37.0. Individual checks and hash matches are separate from an independent replay or a full graph audit.

`Receipts.json` records the verified source, output, log hashes and ordered libraries. The successful logs are [block](../../reports/orb-det-patch29/PrimeOrbMinor29-3.log), [exact](../../reports/orb-det-patch29/PrimeOrbMinorExact29-2.log) and [local](../../reports/orb-det-patch29/PrimeOrbMinorLocal29-2.log). Earlier numbered attempts are retained as diagnostics. Each printed axiom set consists of propext, Classical.choice and Quot.sound.
