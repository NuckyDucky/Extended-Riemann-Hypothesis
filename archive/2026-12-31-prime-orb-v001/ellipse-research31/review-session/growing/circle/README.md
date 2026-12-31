# Two circle averages

Import CircleMean31 with the single path in CircleMean31-Libs.json. All theorems are in E31.CircleMean.

For a positive radius ρ and 1 < ρ ‖z‖, outside gives zero for the circle average of q ↦ (1 − qz)⁻¹. After scaling to radius one and inverting the angular parameter, the integrand on the unit circle equals t/(t − ρz). Its denominator stays nonzero on the entire closed unit disc. The complex mean value theorem therefore evaluates the average as zero. The strict inequality excludes poles on the contour.

For a positive ρ and summable k ↦ ‖a k‖ρᵏ, series gives a 0 for the circle average of q ↦ ∑ a k qᵏ. The summable bound holds on the closed disc by term_bound. It gives boundary continuity and holomorphy on the interior, so no enlargement of ρ is required. The two sphere continuity lemmas outside_continuous and series_continuous have the same arguments as the mean identities. Theorems series_diff and series_closed expose interior differentiability and closed-disc continuity.

## Verification

Check3.log is the successful Lean 4.37.0 run with seven standard axiom reports. Verify.py checked source, receipt, artifact hashes, object hardlinks and library paths. Verified.json records the result for project circle-64446458e1 at pin d3a450ddc6b937f5f2b25b98378debaf743ff99226906ebcac2de03f36275a3f. The new graph was awaiting publication at the workflow snapshot. No independent rebuild of Mathlib is claimed.

Full supplier audits at mathlib437 revision a5a727240511b2e04f0a4a15031b96e8604f1494542779af10b40310b7c19246 reached 47,242 declarations for DiffContOnCl.circleAverage, 47,399 for Complex.differentiableOn_tsum_of_summable_norm and 36,135 for Real.circleAverage_zero_one_congr_inv. All three had zero missing edges, permitted axioms and sorryAx unreachable. The first discovery bridge led to FieldTarget.PrimePairs.polynomial_of_edges, using a numeral lower bound and Complex.norm_ofNat for strip growth. Bridge.json confirms both paths. That consumer assumes a globally differentiable function and edge bounds, whereas the two applications here only need continuity on a closed disc and differentiability inside it. The prior index also includes a separate project-specific definition named circleAverage. This module uses Real.circleAverage from the pinned Mathlib.
