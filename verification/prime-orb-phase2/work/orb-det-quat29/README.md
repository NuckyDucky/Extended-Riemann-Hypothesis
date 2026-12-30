# Ordered quaternion scans and a height-four forcing condition

These private results concern signed binary lists of length w+2, with w at least three. The numerical criterion takes arbitrary legal internal widths. The example realizes every choice of full-width splits. It does not show that every list admits the required masks.

## A criterion that can be checked on the readings

Write Tᵢ for the integer readings and I for the crossed identity. For a chosen j, suppose a marking f of pointwise absolute value at most four kills I and every Tᵢ except Tⱼ, and detects Tⱼ. No test for the full list is assumed. Deleting j leaves w+1 legal binary columns. The checked `PrimeOrb.Triangle.one_more` gives g killing those columns with |g| ≤ 2^(33w) and a nonzero integer target reading. Then

    D = ⟨f,Tⱼ⟩ ⟨g,I⟩ − ⟨g,Tⱼ⟩ ⟨f,I⟩
      = ⟨f,Tⱼ⟩ ⟨g,I⟩ ≠ 0.

The marking ⟨f,Tⱼ⟩g − ⟨g,Tⱼ⟩f kills the whole list and reads D on the target. Its height is bounded by 8 · 2^(39w), at most 2^(40w). [transverse and preserve](PrimeOrbResponse29.lean) therefore force every height-four relation among I and the other columns to hold on Tⱼ in any failure of separation at 40.

For four inputs a,b,c,d, use the difference U(a)−U(b)−U(c)+U(d). [rectangle and multiplicity](PrimeOrbResponseRect29.lean) show that, in any height-40 failure, every quadruple of inputs with target difference zero has either no nonzero column differences or at least two. Inputs can repeat, so taking c=d includes the collision test.

## Normalization

Place the column reading on the j quaternion axis and the target reading on k, earlier factor on the left. With the two response vectors as increments, twice the signed triangle area after closing the chord equals the i component of `PrimeOrb.QuaternionArea.integral`, which equals D. The mixed jet component is 2D. Reversing the two responses negates D.

For [full scans](PrimeOrbResponseScan29.lean), each input x contributes the pair (f(x)Tⱼ(x), f(x)I(x)), with one arbitrary order per mask. Let F and G denote the two scans. Compare the integral on F followed by G to the integral on G followed by F, retaining the same internal orders. The two intrinsic areas cancel by `PrimeOrb.SignedArea.fold`. The difference of i components is 2D and the mixed jet difference is 4D. This makes one unequal exchange sufficient, and the same pair works in every order.

## What the four-point test adds

The [family](PrimeOrbResponseFamily29.lean) allows arbitrary uᵢ+vᵢ=w. All face entries have magnitude one. Up to the common multiplier 2^(2w), its first three readings are AB, A and B, where A and B change sign at zero on the first and second letter, respectively. The rest depend on the first letter alone. The other readings determine the omitted product AB on each point, ruling out a two-point collision for that omission. Four diagonal inputs, alternating the first two letters over {0,1}², have target difference zero and isolate the product with difference 4 · 2^(2w). Consequently one pair of masks gives an absolute full exchange of at least 8 · 2^(2w) in every internal order. This is a sufficient construction. Other families may require different tests.

## Boundary case

[Ones.limitation](PrimeOrbResponseOnes29.lean) uses the same arbitrary full-width splits with every entry +1. For every w > 0 all readings are 2^(2w) on every point, and a difference of one diagonal and one off-diagonal point already gives separation at height 0. At every height any mark killing all other columns also kills the omitted one, so every response determinant and every full exchange vanishes. The force of the criterion is conditional. This example is already separated, hence gives no objection to a proof restricted to difficult lists.

## Verification

`AreaPin.json` and `TrianglePin.json` contain the two matched loaded imports. Their ordered libraries combine as the area library, the common unified library and the triangle library. All 389 overlapping top-level object comparisons matched. Each subsequent local import used a direct checked receipt with verified source and object hashes. The guarded Lean 4.37 checker recorded the local receipts listed in `Checks.json`. The successful logs alone provide evidence. Earlier failed attempts remain separate. No independent full replay was run.

[Audit log](../../reports/orb-det-quat29/PrimeOrbResponseAudit29-1.log) records independent walks through all used constants, including type dependencies. Each route excluded the 18 listed names, including historical pricing, Triangle.rigid and Triangle.forced_ratio, and returned zero missing. The geometric identities do not reach Term.width or CylinderTest.read_bound. The quantitative height-40 claims and the full-scan witness reach both. The absence of a projection in one walk does not remove the constructor's legality constraint. Each successful file prints only propext, Classical.choice and Quot.sound. Consult `Checks.json` for exact source and object hashes, paths to receipts, successful logs, and catalogue state. `Verify.ps1` checks the local files and reads current catalogue state without launching proof jobs.

For `import PrimeOrbResponseScan29`, pass `InputsPrimeOrbResponseAudit29.json` as the ordered project libraries to the shared checker. The example and integration files remain private.
