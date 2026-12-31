# The cubic over the quadratic extension

[RootSquare31.lean](RootSquare31.lean) uses Mathlib directly. [b5.log](b5.log) exits 0 on the Lean 4.37.0 shared gate with eight standard axiom reports at lines 23–26 and 35–38. No independent graph audit. Earlier logs are diagnostics.

Source SHA256 F1CBB7E4A76AFA61E43EE6797934AF81BD6090AABDB0811E6B16C6D0C54A233B

Log SHA256 F635BCDE9C2C00401BED1A3F0FBE8A06B0B313FC0C10D5C073D7033A67ADDD35

All names have prefix PrimeOrb.RootSquare. count at 7 filters the whole field for x³−x−1=0. count_roots at 16 proves equality with the cardinality of the distinct polynomial roots. The filter is the one used in Discriminant23CutoffAudit.cubicRootCount_eq_filter. The older Discriminant23CubicRootTrace.lean at line 20 uses a prime test and roots.toFinset.card. OrbSextic.lean at line 93 uses the older split indicators. These are source comparisons only. This file has no legacy imports.

split_count at 22 uses the identity (18x−27)f+(−6x²+9x+4)f′=23. At any characteristic other than 23 two distinct roots force a third. count_ne_two at 87 gives the base-field consequence. At characteristic 23 the factorization (x−10)²(x−3) gives exactly two roots, by ramified at 65 and count23 at 78. A local Fact instance for 23 is used.

quadratic_split at 92 handles reducible quadratics by linear factors and irreducible ones by divisibility into X^(p²)−X. no_root at 103 rules out the irreducible cubic by the contradiction 3 divides 2. square_count at 119 applies to any field K with Fintype, DecidableEq, Algebra (ZMod p) K and Fintype.card K=p². N at 144 uses GaloisField p 2 and N_eq at 148 proves the formula for all primes. No weight or analytic identification is assumed or proved.
