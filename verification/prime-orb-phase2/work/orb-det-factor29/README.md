# Factorial cofactor bound at width fourteen

[PrimeOrbFactor29.lean](PrimeOrbFactor29.lean) imports PrimeOrbDeterminant29 only. The construction follows the [rational basis and sampling proof](../orb-det-visible29/PrimeOrbMinorVisible29.lean) from PrimeOrb.Triangle.Minor.witness_at. It keeps the smaller square minor consisting of the selected columns other than the pivot. The resulting bound depends on the other columns alone.

## Bounds

* PrimeOrb.Triangle.Minor.det_factorial uses the permutation expansion to bound the absolute determinant of an n by n integer matrix by n! L^n for entries of absolute value at most L.
* PrimeOrb.Triangle.Minor.cofactor_factorial applies this to the minor obtained by removing the selected row and column. Every cofactor used for a single pivot is bounded uniformly, with no entry hypothesis on the removed row.
* PrimeOrb.Triangle.Minor.witness_factorial takes arbitrary finite observations X, any Y : X → ℤ and a family B of r integer vectors on X. If Y lies outside their rational span, the B entries are bounded by 2^(2w) and r! (2^(2w))^r ≤ 2^(Cw), there is an integer mark bounded by 2^(Cw) annihilating B and detecting Y.
* PrimeOrb.Determinant.visible_factorial applies the previous result to any binary legal family of size r+1 at a Needed pivot.
* PrimeOrb.Determinant.fourteen gives Oriented 33 t p ↔ Needed t p for every binary legal t : Fin 16 → Term 14 and every p : Fin 16.

Here 15! = 1,307,674,368,000 < 2^41. Consequently 15! · 2^420 < 2^461 < 2^462. The width-fourteen proof checks the required weak bound by kernel reduction. It uses [exact_height](../orb-det-main29/PrimeOrbDeterminant29.lean) with the uniform height-33 separator. This criterion imposes no linear independence on the remaining fifteen columns.

The [successful guarded check](../../reports/orb-det-factor29/PrimeOrbFactor29-6.log) reports only the three standard axioms and two style suggestions concerning local letI declarations for the canonical Fin decidable equality. `checked.json` records matching source, object, receipt, log and ordered project_libs. Earlier failed development logs are excluded from the result. The application is checked against the imported library and has no separate whole-graph audit here.
