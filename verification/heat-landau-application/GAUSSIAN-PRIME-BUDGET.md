# Gaussian prime-power budget and ordered-prefix application

The previous run 48404340152 verified all five Gaussian modules by strict compilation, standard axiom audit and independent kernel replay. The remaining four jobs were blocked solely by the unnecessary-sequence-focus linter in FrobeniusWeightedBlocks; its eight selected declarations had clean axioms but the module did not have an accepted replay. Replace the flagged focus separator by ordinary tactic sequencing.

New independent targets:
- GaussianAbsMass: bound each Gaussian atom by the absolutely summable Dirichlet norm mass at any real exponent in [0,2]. The normalized log reading is bounded by that mass times exp((theta-1/2)*u).
- Discriminant23GaussianPrimeBudget: actual complete field coefficients, split into primes (including 23) and all remaining powers. Reuse RationalPrimePowers.correction_summable at theta>1/2; the higher-power log reading is subexponential. Construct the prime-only pole receiver with the analytic correction.
- Discriminant23GaussianAreaTransfer: transfer the cofinal positive area budget in both directions between the complete and prime-only readings, using the already verified CylinderSmoothing.cofinal_area_transfer.
- Discriminant23SquareGaussian: reuse the historical S3 Adams trace identity to obtain b(p^2)=b(p)-log(p)*(1-sign(Frob_p)) at unramified primes; verify the signed inequality at every rational prime, including 23, and the weighted finite Gaussian consequence.
- GaussianOrderedPrefix: exact finite partial summation and a one-sided bound by the signed ordered prefix, using the nonnegative Gaussian weight drops.

The prime-power transfer uses the absolute summability of the higher-power series, not a conjectural estimate. The global signed prime area budget itself remains the arithmetic hypothesis. All new candidates require strict verification; no changes to the existing verified Gaussian modules, supplier archives, verification gates, or main branch.
