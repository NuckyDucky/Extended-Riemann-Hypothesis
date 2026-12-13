# Finite channel-integral verification

Both the raw-prime and four-scale sifted integrals pass the requested threshold in all six windows. Every verdict and dominant-channel identification uses disjoint integer enclosures. The displayed decimals are rounded summaries.

| X | Primes | Higher pulses | Sifted integral | Raw % of threshold | Sifted % of threshold | Sifted mass / parity / trace | Largest sifted channel and share |
| ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| 13^7 | 91 | 1 | 1.9265442793e-8 | 0.320823% | 0.315377% | 13.60% / 27.23% / 59.17% | (3, trace), 36.92% |
| 2^28 | 382 | 0 | 1.7376044519e-8 | 0.284034% | 0.284034% | 26.15% / 31.01% / 42.84% | (0, trace), 27.38% |
| 2^31 | 2,967 | 0 | 2.1433151349e-8 | 0.349625% | 0.349625% | 20.53% / 20.59% / 58.88% | (1, trace), 21.13% |
| 2^34 | 23,044 | 0 | 3.3436135636e-8 | 0.544289% | 0.544289% | 31.76% / 46.02% / 22.22% | (2, parity), 17.53% |
| 127^5 | 43,811 | 1 | 1.9081749689e-8 | 0.310364% | 0.310419% | 30.04% / 22.86% / 47.10% | (2, trace), 26.52% |
| 10^11 | 228,239 | 0 | 1.2007322742e-7 | 1.903670% | 1.903670% | 18.17% / 14.87% / 66.96% | (3, trace), 22.51% |

## Enclosure method

With t = exp(x), each channel is a piecewise-constant sum of class pulses, with log(t/A) subtracted only from channel (0, mass). Here A is the left endpoint in the t coordinate. The existing modular Frobenius classifier is reused, and each pulse at n = p^k has weight (n−1) log(p)/n². The sifted model includes the k coprime to 6. Its two higher pulses are 13^7 and 127^5. At single cut points the two side readings may differ. The pointwise maximum over these readings agrees almost everywhere with the function integrated here.

The executable uses outward-rounded integer intervals on a 10^48 lattice, with geometric tail bounds for the log and exp series. The first and second moments are integrated on every cell using closed-form antiderivatives. Energy is the second moment minus the first moment squared divided by B−A, where B is the right endpoint in the t coordinate. The JSON records both moments' derived energies and the minimizing channel offsets. It also records the four independently accumulated residue-score energies. Orthogonality of Q gives their exact sum as 16 times the trace energy. The program checks this identity by intersecting the respective interval enclosures. On the smallest window a separate pairwise covariance sum agrees with all 12 channel enclosures and all four residue-score enclosures, for both models.

## Reciprocal-measure replay

For p ≤ q, the covariance kernel for steps at p and q with measure dt, divided by pq, equals the step covariance kernel for dt/t². Both evaluate to (B−q)(p−A)/((B−A)pq). Expressing the log(t/A) and t−A centerings as step superpositions with respective densities dp/p and dp gives the same identity for the continuous and mixed terms. The direct replay instead integrates the path with jumps (1−1/n)log(p) and central drift t−A against dt/t², then minimizes with respect to the reciprocal-measure mean. It uses independent moment formulas. Its enclosures overlap the primary enclosures for every channel and all four residue scores on 13^7 and 127^5, raw and sifted.

Removing the factor (1−1/n) changes the total reciprocal-measure energy by the following relative amounts, rounded here.

| X | Raw | Sifted |
| ---: | ---: | ---: |
| 13^7 | +2.2243154e-8 | +2.2399758e-8 |
| 127^5 | −8.80370e-10 | −8.78336e-10 |

These are finite computations for the specified inputs and offsets. The cofinal hypothesis in MeanChannels.lean quantifies over arbitrarily large T.

Run `python -B verify.py --windows` from the parent directory to repeat both evaluations in a temporary directory.
