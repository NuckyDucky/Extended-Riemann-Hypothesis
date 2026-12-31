# Power closure of the paired logarithmic rows

Write A(n) = (Λ₀(n), Λ₁(n)), using the logarithmic coefficients of EllipseInverse30 through TiltRead31. Theorem names below are in E31.PairedArea.

For every natural number n, row_step proves A(n³) = (Λ₀(n), Λ₀(n)). In particular, cube_delta gives Δθ(n³) = (1−θ)Λ₀(n) for every real θ. The operator U3 f(n) = f(n³) is idempotent on all real linear combinations of Λ₀ and Λ₁. Its kernel there consists exactly of scalar multiples of Λ₀−Λ₁. The proof uses Λ₀(23) = log 23 > 0 to test the coefficient of the mass row.

For each n there exists q in {2,3} such that, for positive j, A(nʲ) depends only on whether q divides j. The choice of q may depend on n. This is row_switch. Consequently row_gcd_six reduces j to gcd(j,6), and row_lattice gives the stronger multiset equality

    {A(nʲ), A(nᵏ)} = {A(n^gcd(j,k)), A(n^lcm(j,k))}      (j,k > 0).

Indeed the two divisibility tests on the right are the conjunction and disjunction of the two on the left. Both retain multiplicities. With j = 2 and k = 3 the result compares n, n⁶ with n², n³. The separate row_multiset proof uses the explicit direct or swapped equality in row_perm. Theorem all_tests passes this identity to any function of the two real coordinates with values in an additive commutative semigroup. Theorems det_sum, energy_sum and root_power_sum specialize it to signed determinants, arbitrary real functions of the negative area, and all natural powers of its square root.

The prime-power proof compares baseAt g (i*j) for n = pⁱ, keeping log p fixed. At 23 the pair is constantly (log 23, log 23) on positive powers. For a product of two coprime nonunits, all positive powers have pair (0,0) by the two inverse identities. Both 0 and 1 are included. Positive exponents matter since n⁰ = 1 has vanishing logarithmic row.

## Verification

Check3.log is the successful shared Lean 4.37.0 check of RowClosure31.lean with 20 standard axiom reports and no warnings. Verify.py matched the source SHA, capture, receipt, library order, object hashes and hardlink identities. Verified.json records the result. Use RowClosure31-Libs.json in order for downstream builds. The build receipt pin is 0f2ab89dd9cb369c3f54033033129a7f9f662197e2f01a288b1c809613a0a29e for area-closure-dfccee1888. The engine reported indexing paused for memory headroom and the subsequent workflow still awaited publication. This verifies the file against the saved inputs without claiming an independent replay or complete downstream graph audit.

The source search led to EllipsePowers.baseAt, mirrorAt and turnAt. In the engine discovery for EllipseInverse30.regular_log the first cross-project link used from_other to supply the nonprincipal split Rule for OrbCrofton.ellipse_transfer at p > 23 through transfer_of_rule. Bridge.json records both paths over 10,271 reached declarations, zero missing. The required conclusion here concerns every n and arbitrary powers. That uses Product.regular together with mass_log and regular_log and a separate ramified argument. The scout also located the alternate discriminant23_standardTrace_adams route in S3PrimePowerHarvest.lean, which is unnecessary for these row identities.
