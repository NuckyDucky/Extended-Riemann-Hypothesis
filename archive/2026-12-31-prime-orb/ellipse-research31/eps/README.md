# Quadratic character harmonic estimate

[Eps31.lean](Eps31.lean) imports Mathlib alone on Lean 4.37.0 and stable Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The successful third check [Check3.log](Check3.log) has eleven public declarations with propext, Classical.choice and Quot.sound only. The first two checks had a reserved identifier and a dependent rewrite error. The captured [receipt](Receipt.json) matches the source and object. The artifact directory relative to work/lean-research-engine is .data/projects/checked/3ee95db777ce12acce2b7fe797a5960d337dac39513c9f24c57376fe6d9046bb/1ded19eb28940d5d3c82764e041574b19aef36ab154c217909dc955fe979d0f1.

## Results

Write P(n) for the periodic partial sum table with P(0)=0 and maximum 5. The proof checks all 23 successive differences by kernel reduction modulo 23 against the eleventh power. The residues determine the signed value uniquely because the difference and the Legendre symbol both lie in [−1,1]. E31.Eps.diff_legendre and epsilon_eq identify the actual character at every natural input, including 0 and multiples of 23. The completely multiplicative identity epsilon_mul follows by legendreSym.mul.

With H(N) the harmonic sum, step and small give the recursion and exact H(9)=5401/2520, with all earlier values at most this constant. The key estimate, envelope_anti, proves the sequence

    U(N) = H(N) + (5 − P(N))/(N+1)

is decreasing in the weak sense. In fact U(N) − U(N+1) = (5 − P(N+1))/((N+1)(N+2)). The theorem harmonic_le_envelope allows any cutoff m ≤ N, giving H(N) ≤ U(m). Taking m=9 proves strengthened and bound, with the optimal uniform constant. Taking m=23 gives tail_bound with constant 31758589/15519504 ≈ 2.04637, improving the uniform constant ≈ 2.14325 for N≥23.

## Consequence for mass, written only

For Y a positive integer, C=5401/2520, D=31758589/15519504, and H₁ the ordinary harmonic sum, expansion of m=1*ε gives

    Hₘ(Y) ≤ D H₁(Y) + (C−D) H₁(22).

Indeed the D estimate applies when k≤Y/23 in the outer sum over k. Set q=floor(Y/23)+1. Group the remaining k by r=floor(k/q) between 1 and 22. Each group contains at most q terms k≥rq, so its reciprocal sum is at most 1/r. This yields the displayed finite correction without any integral bound. Taking a general m≥9 as the envelope cutoff replaces D by U(m) and 22 by m−1. This can be optimized per Y and combined with the previous bound C H₁(Y).

## Search and evidence

Night prior on Legendre 23 found the historical sign23 and quadratic reciprocity analysis. The erh437 sign23 definition is the real cast of the exact symbol used here. History.json, Equiv.json and Get.json record the sign23_character route. Discover.json first related mass23_of_nonvanishing to rational_extends and at_target. The former extension requires a zero-free rectangle for the pole-removed zeta input. Twisting also needs the corresponding Dirichlet L-function input, and at_target then gives the estimate for the support-restricted prime mass through mass_of_primes. Audit.json finds both requested edges but truncates traversal. No independence claim rests on this path, and Eps31 imports none of it. No new module graph audit, award or publication was undertaken here.
