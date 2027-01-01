## Section guide

Line numbers refer to the pinned file above. The common prefix is Paper44, except where a supplier is identified separately.

| Section | Lean result | Meaning and limits |
|---|---|---|
| 1 | Modes.recover_U, recover_V and mode_energy, line 72 | Recover both coordinates and compute the energy for arbitrary complex totals. |
| 2 | Group.decomposition_mul and decomposition_one, S3.faithful, generated and coeff_conv, lines 155 and 3060 | The six-element group acts faithfully on three letters and gives every permutation. Its function convolution agrees with the six coefficients of the real algebra. Both inverse maps and multiplication in the scalar and matrix coordinates are checked. |
| 3–4 | PrimeOrb.QuatPlane31.realize_recover, normal_image, spin3_formula and axis23 | The square-root lift gives the plane map and signed height. Recovery requires the full image and nonzero scale. |
| 5 | Axis.word_upper_left_average_prod, line 661, and word_upper_left_primitiveRoot_sum_prod | Exact upper-block identities for the ordered product. The sum over powers of a primitive root equals the length times the product. The matrices here are normalized and the saved scalar factors are external. |
| 6 | Memory.memory_lower_bound, Dilation.build_spec, Shift.iterate_plane, Bilateral.compress_pow, lines 776, 796, 2344 and 2560 | The finite list uses fresh coordinates. Repeated gates use an actual invertible cyclic shift, with M+1 slots in the indexing of Shift. Bilateral uses all integer indices. The lower bound is for one invertible real-linear extension and a nonzero vector with all the specified projected iterates zero. |
| 7 | PhaseLink.ramified_even, ramified_odd, unitRow_sum_norm_sq, Physical.amp_parseval and unramified_phase_independent, lines 2581 and 3352 | The physical rotation at repeated powers, orthogonal rows and integrated energy for arbitrary constant block and angle. Positive exponents are paired up to 2M with zeros allowed. Phase independence for block-diagonal lifts uses zero initial height. |
| 8 | BalanceJoin.cyclic_quaternion_energy_attains, line 2106, WaveBalance.cyclic_fourEnergy_isLeast and simultaneous_interval_minima | Exact integer minimum and quaternion coordinates for each interval of monotone class prefixes. This is for unit weights. |
| 9 | NumberRows.four_counts, summary_630651, power23_cutoff, lines 2936–3059, and Census.checkCensus, line 3530 | The kernel checks the arithmetic of the reported moments and cutoff. The prime enumeration runs during compilation. See below. |
| 10 | Roots.count_eq, line 2204, Primes.counts_all and Ellipse.Product.multiplicative | The cubic root count minus one equals the signed coefficient at every prime. The proof uses PrimeOrb.Descent31.mark_eq and E31.Pair.counts. This verifies the conclusion by previously checked results. The paper also gives a class-field derivation. |
| 11 | Primes.doubled, Weights.doubled_sum and Bridge.three_equations, line 2180 | All three identities use the representation counts, arbitrary real weights and distinct primes greater than three excluding 23. |
| 12 | Charge.adverse_charge_error, line 1128, Window.adverse_sum_sq_le, Cell.X_sq and pure_cell_eq | The true signed comparison and the two residue comparisons with the signs retained. |
| 13 | Partition.bin_endpoints, sum_bins, PrimeApply.prime_spline_diagonal_le and Bound.prime_adverse_upper, line 3213 | The logarithmic partition has the ceiling number of cells, the last endpoint is included, each prime is counted once, and the diagonal is bounded by 8(log 16)² k². The conclusion uses the exact bin populations and signed weights, with a filter tending to infinity. Either displayed arithmetic comparison is a hypothesis. No unconditional estimate or zero exclusion follows. |

## Integer verification

The Lean program uses a sieve through 1261302, computes Xᵖ modulo the cubic and compares the two Frobenius iterates with a polynomial gcd computation at each sieved prime. These methods share the sieve and modular power. The kernel separately checks the square reduction in Census.square_triple. The run gave the following results.

* On (630651,1261302] the moments are −137, 169 and 45868. The three signed results are −44844, 1462 and 46306.
* Through 2²⁰ the counts are 27412 turn, 41206 swap, 4 ramified and 13645 split, totalling 82267. Each record is classified by its underlying prime.
* [Check.py](../../docs/preprints/2027-01-01-quaternions/Check.py) enumerates integer lattice points. [CheckRoots.py](../../docs/preprints/2027-01-01-quaternions/CheckRoots.py) computes the polynomial gcd by division. Both independent checks agree with the Lean computation for the quantities each checks.

The runs verify data by computation. The raw counts are not propositions obtained by kernel reduction. No runtime result or additional axiom is used to prove the general theorems.
