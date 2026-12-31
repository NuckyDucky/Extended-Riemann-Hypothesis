# Finite two-circle correction

The formulas are in Blend31.lean, namespace E31.Blend. For M a natural number, including zero, and complex u ≠ 0, L, J, put

    h = −i L / 2,     b = −2 M L − 2 J,
    P = u exp(h),     A = u exp(b),
    C = P exp(−i Log(A/P) / (4M−i)).

Under −π < Im(b−h) ≤ π, exact_blend proves

    C = u exp(2 i J / (4M−i)).

The shared term L cancels exactly. With t = 2 ‖J‖ / √(16M²+1), relative_error proves ‖C/u−1‖ ≤ t exp(t). The estimate follows by bounding the exponential derivative on a closed disc through the residual exponent. The sufficient condition (2M+1/2) ‖L‖ + 2 ‖J‖ < π implies the branch inequalities by no_wrap, giving relative_error_small.

Theorem exact_winding also gives a formula without the branch hypothesis. If k is the integer such that Im(b−h)−2πk lies in (−π,π], then

    C = u exp((2 i J − 2πk) / (4M−i)).

The interval includes +π and excludes −π. The extra term is necessary when k is nonzero. All conclusions are finite and assume the two input parametrizations. No estimate on L or J as M grows is asserted here.

## Evidence

Project blend-80dd15bb0e, shared Lean 4.37.0. Check2.log reports eleven theorems, each with propext, Classical.choice and Quot.sound, and no warnings. Verify.py checked the source, receipt, manifest, library order and artifact identities. Verified.json records the build receipt at 362a5a08d2ee85ef9ff40e7fee5c2da02d275f5ea3dd56c4f36bc326933c076c.

BoundState.json records the matched loaded revision bf43ec005390fbc0603891276f17998f52b08b7263ce0175e5b5d755d18df433. Audits.json covers all eleven reported theorems, each complete with zero missing, both axiom checks passing and no sorryAx hits. The focused audits in relative_error.json and exact_winding.json confirm the required supplier paths over 20,458 and 17,442 declarations respectively. These are loaded graph audits. No fresh rebuild of the transitive Mathlib imports is claimed.

The prior search returned unrelated scalar and p-adic log_exp statements. The first discovery bridge was SuperZeta.UnitGrid31.centered using Complex.exp_add to combine a node with a center shift. It supplies the exponential-product step only. The complex principal logarithm requires the separate branch hypothesis, or the integer correction in Complex.log_exp_eq_sub_toIocDiv. The audit in Bridge.json confirms that earlier path.
