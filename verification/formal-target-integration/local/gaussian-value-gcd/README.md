# Scalar GCDs and field descent

For an integral generator with minimal polynomial `f`, let `P(m)` be the product of the rational primes in the dyadic cell, and let `G(f,m)` be the GCD of `P(m)` with the product of the absolute values of `f(0), …, f(m−1)`. The arithmetic module proves that this GCD divides the polynomial quotient index over every number field. For a Galois field of degree `d`, the index equals `G(f,m)^d` once `m` is at least 4 and past twice both the generator exponent and the absolute discriminant. [Arithmetic source](../../../erh-backward/GaussianNormWitnessCells.lean)

The original field cover consists of Galois fields `L` over the rationals containing a primitive twelfth root of unity and an embedded copy of the discriminant −23 splitting field. Write `B` for the commutator-fixed field and use an integral generator of positive exponent in each field. The joint module independently replays three sufficient conditions for the original `ExtendedRiemannHypothesis.Statement`.

| Field range | Required cofinal positive cell-area estimate |
| --- | --- |
| Every rational Galois field `L` | Integer cell length minus `[L:ℚ] log G_L` |
| Only the original overfields `L` | The same absolute score |
| Only those overfields and their commutator-fixed subfields `B` | `[B:ℚ] log G_B − [L:ℚ] log G_L` |

The last score cancels the integer baseline. On late cells set `s = G_L` and `r = G_B/G_L`. The integer `r` is exactly the product of the primes splitting in the lower field and failing to split in the upper field. Its logarithm recovers the original relative nonsplit prime mass. The score is `[B:ℚ] log r − ([L:ℚ]−[B:ℚ]) log s`. [Joint source](GaussianValueGcdDescent.lean)

The sum and difference coordinates in the historical quartic Hermite argument extend to every Galois tower. For some integer `t`, the congruence `G_B ∣ a−tb` is equivalent to `r ∣ a+b` and `s ∣ a−b` together. The minimum nonzero `|a+b|` equals `r`. A lattice point attains both `a+b = r` and `a−b = s`. Bounding a nonzero sum coordinate from above can therefore supply the required estimate. Identifying the original quartic Hermite slope with this tower slope still requires the prime-label identification for that particular field. [Historical quartic lattice](../../../../validation/alpoge-super-zeta/gaussian-prime-windows/GaussianHermiteResidueLattice.lean)

Each sufficient condition retains the original cofinal positive-area hypothesis. The universal Gaussian area estimate and the unconditional ERH declaration remain open. The Gaussian grid equivalence uses the positive Gaussian integral. [Historical relative-area assembly](../tenth-pass-joint/TenthPassERHLinked.lean) · [Gaussian grid source](../../../erh-backward/GaussianDyadicArea.lean)

Windows Lean strictly compiled the joint source with eleven allowed axiom reports and independently replayed its kernel object. The three archived assembly suppliers matched their recorded source and object hashes and passed fresh kernel replay. The finite computations obtain quotient indices from maximal minors of the defining relations. They also check the congruence in the biquadratic field of square roots of 2 and 3 and in the fifth cyclotomic field over its real quadratic subfield. [Native receipt](../../evidence/gaussian-value-gcd-20261210/native-receipt.json) · [Finite integer checks](../../evidence/gaussian-value-gcd-20261210/quotient-lattice-cases.json) · [Computation](../../evidence/gaussian-value-gcd-20261210/check_quotient_lattice.py)

### December 10 Step 5 correction

Both split products on the restricted cover use only primes congruent to 1 modulo 12 once the cell endpoint reaches 6. In particular, the archived sextic overlap at 47 and 59 contributes zero to both products. The degree-weighted difference of the two split-prime suffix counts recovers the relative score exactly after logarithmic weighting. Liu's ideal von Mangoldt coefficients now connect to the native number-field coefficients, with the quadratic twist retained in the crossing sum. [Proofs and remaining estimates](../liu-step5/README.md)

The GitHub replay receipt identifies the hosted arithmetic jobs, their source hashes and the digests of their archived evidence. The native receipt identifies the Windows joint proof. The source-census tests recompute the finite lattice examples and check the published transcripts and arithmetic source hashes. [Hosted receipt](../../evidence/gaussian-value-gcd-20261210/hosted-receipt.json) · [Checkpoint tests](../../tests/test_gaussian_value_gcd_checkpoint.py)
