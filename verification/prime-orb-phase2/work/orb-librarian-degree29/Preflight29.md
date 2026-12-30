# Reciprocal degree and square projections

Static review of [OrbDegree29](OrbDegree29.lean#L108) at d022a870f57f and [PrimeOrbSquareDegree29](../orb-phase2-29/PrimeOrbSquareDegree29.lean#L33) at 9d154378b37e. The [local log](../../reports/orb-librarian-degree29/OrbDegree29.log) showed only Lean 4.37 and dependency preflight at inspection. No kernel verdict inferred.

## Dependency and type checks

The first module uses Mathlib only. The consumer adds [Fans](../orb-phase2-29/PrimeOrbFans29.lean#L16) and [Balance](../orb-phase2-29/PrimeOrbBalance29.lean#L98), both Mathlib-only sources. Degree29 permits independent universes for the field and both finite index types. The consumer specializes to Type and permits different fields for the two projections. No characteristic, nonempty-index or field-order assumption enters the matrix bound. All local divisions and rank comparisons are rational.

* Lines 24–41 use global row and column counts. The witness at the nonzero entry makes both denominators positive. The reverse sum_filter rewrite is in the right direction. If field_simp fails to discharge the cast guards at 41 or 97, pass explicit nonzero rational casts obtained by exact_mod_cast from hr.ne' and hc.ne' where applicable.
* Lines 49–63 agree with span_induction. Its four cases are membership, zero, addition and scalar multiplication. The selected column is outside the smaller span by evaluation at the chosen row.
* Lines 65–106 keep denominators fixed during column deletion. The minimizing row is chosen only among rows active on U. Every row incident to a removed column is active. The smaller space has strictly smaller finrank. The filter partition takes U, predicate, then summand. The empty case uses Lean's ite_eq_right on a negated condition. Line 113 matches finrank_span_range_col.
* Consumer lines 20–54 use injectivity for the two fibre bijections and exact support for surjectivity. The reverse sum_prod_type' rewrite and sum_of_injective argument order agree. If inference stalls at 49, supply the map explicitly as fun x => (u x,v x). Lines 101–107 order the multiplicities pr, qs, ps, qr. The two reciprocal caps and four fan caps enter rigid in precisely the required order. Positivity follows from the point x, so an empty alphabet makes the pointwise statement vacuous.

## Reuse boundary

[sample_bound](OrbDegreeAPI29.lean#L31) already handles an injective subset of nonzero entries using the full degrees. For an external larger mask containing the support, enlarge the denominators pointwise by cardinal monotonicity and apply sample_bound. This still bounds the sum by the rank of the original matrix. A sampled subset alone need not have rank small enough to replace that rank unless one applies the argument to the masked matrix itself.

For equality with larger denominators and a subset of entries, every omitted nonzero entry would lose a strictly positive summand. Every strict denominator enlargement on an incident row or column would also lose positive mass. Thus equality requires full coverage, unchanged incident degrees and [Winner29.Cross](OrbDegreeEquality29.lean#L14), and these suffice by [equality_iff](OrbDegreeEquality29.lean#L212). Extra mask edges between unused rows and unused columns are harmless. The [winner deficit](OrbWinner29.lean#L154) already tracks the intrinsic losses. These sibling files are outside the consumer import cone. This comparison is written reasoning only.
