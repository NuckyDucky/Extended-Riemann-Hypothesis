# Reading the three classes from one parameter

For a prime p other than 23, write L = log p. The three readings I, T, S use one identity, one turn and one mirror representative respectively. Each reading is the hit multiplicity times L/6. Accordingly I + 2T + 3S = L. The labels below describe the Frobenius class at p.

| Class | I(p) | T(p) | S(p) | I(p²) | I(p³) | I(p⁶) |
|---|---:|---:|---:|---:|---:|---:|
| Identity | L | 0 | 0 | L | L | L |
| Turn | 0 | L/2 | 0 | 0 | L | L |
| Mirror | 0 | 0 | L/3 | L | 0 | L |

PowerRead31.lean uses the actual quaternion loop in TiltRead31. For Rⱼ = √(−loop.imI/2) at pʲ and −2 ≤ θ ≤ 1, the identities are

    R₁ − R₃ = 6θ T(p)
    R₂ − R₁ = 6(1−θ) S(p)
    R₆ = 2(1−θ) L.

Theorem recover_three divides the first two identities when θ ≠ 0, θ < 1 and recovers I(p) from the partition. Theorem fixed_cos_three needs just θ = cos θ besides the prime hypotheses. Existence of the fixed point is unnecessary for this implication. The endpoint θ = −2 gives Rⱼ = 6I(pʲ), so I_powers already recovers T and S from the identity reading. At 23 all positive powers have I = L/2, T = 0 and Rⱼ = |1−θ| L for every real θ. The definition sets S(23) = 0 separately. The unramified partition excludes 23.

Theorem weighted_summands uses (p−1)/p² on each recovered summand. Theorem fixed_mask keeps the same finite set P and the same real weight w(p) throughout. In particular, no test at a different prime range is required. These are finite equalities. No cancellation bound follows from them alone.

## Evidence

The shared Lean 4.37.0 check in Check2.log gave thirteen standard axiom reports and no warnings. Verify.py compares the source, capture, receipt, ordered library paths and hardlinked objects against the build manifest. Verified.json records its successful result for area-powers-a2bc80fa70, pin c2c1a1f69a1e59931cc797de9e762b2032980e5d5a6c48f3b7c5ea50dadf4f77. Use PowerRead31-Libs.json in order for consumers. The module was awaiting graph publication at the captured workflow check. The import closure has not been independently rebuilt.

The earlier three modules under ../area-lean have their own Verify.py and Verified.json on pin 4ff5bfde0448fc70b4cee43ca2389d322bca0f05e428741b235f5b9b66e232ac. The successful logs PairedArea31-2.log, DivisorPair31-3.log and TiltRead31-2.log give 17, 13, 14 standard reports respectively. The first two include diagnostic messages. PairedArea31 obtains the signed inverse convolution and realizes twice the moment determinant as the actual quaternion mixed coordinate. DivisorPair31.pair_formula in namespace E31.PairedArea sums over d < e dividing n with squared logarithm of d/e. TiltRead31 supplies the square root at all real parameters through disjoint support of I and T, the finite complex test identity and the normalized energy including the ramification term. Upstream full audits for EllipseInverse30.mass_log and FieldTarget.Spire.Second.readings reached 19,385 and 8,910 declarations respectively with zero missing edges in their loaded revisions. These are supplier audits only.

The Night prior index located fieldCoefficient in EllipseWindow.lean. It counts hits on the identity except at 23. The first discovery bridge for EllipseInverse30.combined led to E31.Double.two_fixed via the specific prime 178481 and two_turn_divisors. Bridge.json confirms the two paths over 14,145 declarations with zero missing. That result addresses simultaneous representation counts for multiples of a fixed product. Here the universal prime hypothesis requires the full finite group table, proved by decide in six_table. The link to arithmetic uses field_read for identity and hit_reading for turn.
