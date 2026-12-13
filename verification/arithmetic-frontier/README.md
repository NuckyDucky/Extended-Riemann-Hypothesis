# Arithmetic frontier (parallel finite research)

Source baseline: 2da4ea73eb65c3f2dbce606afa36e34188c264e6. This isolated branch does not change the local 80-module checkpoint, accepted proof sources, or the historical migration driver. One shared exact finite-field root-count dataset through 2^21 is consumed by 16 independently scheduled jobs, then consolidated by a single summary job. No Lean replay. No unconditional or asymptotic theorem acceptance.

- 4 rank-arrival jobs: prime bands [2^16,2^17), [2^17,2^18), [2^18,2^19), [2^19,2^20), with lookahead to 2^21. Compare both deadlines and retain right-censored waits; Lean range-count indexing is p+1.
- 4 signed excursion and 4 overlap jobs: fixed log-relative width delta=1/4, starting cutoffs 2^10, 2^12, 2^14, 2^16, with rounded right endpoints. Pair allocations obey row/column capacities numerically and compare ascending and descending scans; save allocations for subsequent certification. Numerical gaps, area and overlaps are not directed-rounding certificates.
- 2 factorial-GCD jobs: sample integer cutoffs from 2^8 to below 2^20; compute exact cutoff exponents, evaluate signed log ratios numerically, compare the unrounded ramp. Small independent integer GCD fixtures are included.
- 2 relative-prefix jobs: splitting fields of x^3-x^2-1 (S3, discriminant -31) and x^4-x-1 (S4, discriminant -283); exclude primes dividing the polynomial discriminant, which can differ from the exact unramified set by finite support. The field groups use irreducible reductions modulo 2 and the S4 1+3 factorization modulo 7. Scores use the maximal abelian quadratic sign subfield. These are finite examples, not a proof for all nonabelian extensions.

Definitions: validation/prime-cylinder/PrimeHornRankArrivals.lean, validation/dottie-score/dedekind-mixed-theta/PrimeHornCrossingGaps.lean, validation/prime-cylinder/CylinderPrimePairOverlap.lean, validation/dottie-score/dedekind-mixed-theta/Discriminant23CubicGcd.lean, validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimePrefix.lean.

All artifact digests and a shared dataset hash are checked at aggregation. Artifacts retained for 30 days. Re-run only failed jobs when appropriate; no changes are needed to the accepted branch.
