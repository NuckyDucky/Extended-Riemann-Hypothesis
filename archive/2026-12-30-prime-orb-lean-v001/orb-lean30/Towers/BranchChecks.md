# Branch evidence for the Prime Orb paper

## Final extension

Use [Expansion.lean](Expansion.lean) and [expansion1.log](expansion1.log). This merged source rechecks the entire integrated proof below, preserving its line numbers and adding two theorems on the very same germs. Exit 0. All 71 reports, including the previous 69, list only propext, Classical.choice and Quot.sound. The two additions have reports on log lines 192–193.

* Jets.clock_series at 3916 gives HasFPowerSeriesAt of the regularized Laurent clock, with constant term 2, all odd terms zero and degree 2m coefficient βₘ for m≥1. Combining with canonical gives exactly the printed Laurent expansion after removing π.
* Jets.germ_parameters at 3945 gives both scaled parameter equations and distinct inverse points for nonzero small t. This applies to both Germ witnesses in realized_111.

Source SHA256 5A55EF1D1DB67AC82B7996C287F0633D0BFB0574F148F28881AE0C9A17127CD6. Log SHA256 75F0CAC6CF16143CD3B4F9EB79669610EC4B4E335165570DF09047E6A6F567B2. The source adds Series.lean.txt to the frozen Realization.lean. Count the reports only once.

## Accepted integrated proof

[Realization.lean](Realization.lean) and [realization5.log](realization5.log) are frozen. Shared Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, with all 9 revisions and 8 library paths verified. Exit 0, 69 printed reports including the previous 33. Every report lists precisely propext, Classical.choice and Quot.sound. No additional project libraries. Imports are listed at lines 1–24. No declaration of a new axiom or use of sorry, admit, unsafe or native_decide. There are nonfatal linter warnings. This is a local check, without a claim of independent graph replay or publication.

| File | SHA256 |
| --- | --- |
| Realization.lean | F33805AA466CDC5B2CB9AAE60254EA99815B3D08179BE1D15B24EA7ED9A87B76 |
| realization5.log | 9D76D18E021C825FD621A6B84038D86E848022592AC7A34004649A913BE948EC |
| Joint.lean, preserved | D4858016FE2D2FE804A2BD238F2BA8FC2CB7775C2F07C59BF2618A8D4A42FFF2 |
| joint1.log, preserved | 0A229A54629B814D72BFDDAC178081181E568BB07010925840AD1B5A845C6529 |

The checker used L37/Check-SharedLean.ps1 with the absolute source path. To repeat, check the frozen source directly with that command. CheckRealization.ps1 records the source list and refuses to overwrite the accepted source. The old partial logs in this directory are superseded, including realization1 through realization4.

## Statement inventory

Names below follow OrbTowers30. Line numbers refer to Realization.lean. See [BranchGuide.md](BranchGuide.md) for the scale conversions and [Coverage.md](Coverage.md) for the earlier binomial and binary arguments. The extension removes the previous gap between the coefficient definitions and analytic branch germs.

| Paper | Lines and declarations | Checked scope |
| --- | --- | --- |
| §111, Quantization-main | 3802 Jets.realized_111, log 174 | For each complex d₀ with cos d₀=d₀, one polynomial clock and one rational clock, both analytic branch germs, then for every m≥1 the two normalized analytic coefficient identifications, specialization at 1, least denominator, divisibility, gcd quotient, both 2-adic valuations and polynomial reduction mod 2. |
| §111, Quantization-canon and Quantization-clock | 3680–3683 Jets.lambda, invE, regularClock, 3698 normalized, 3728 beta, 3758 Germ, 3767 canonical, 3797 coefficient | The actual complex logarithm of the multiplier agrees locally with its selected argument. The analytic unit √E/t has value 1 at zero. The punctured identity 2/√E = regularClock/t removes the common π in β. The regularized coefficient is the derivative at order 2m divided by (2m)!. |
| §112, Quantization-param | 3623 ComplexFold.fixed_pair, 3654 physical_parameter, 3863 Jets.physical_alignment | The fixed-pair equations, scalar derivative and multiplier, parameter at κΔ=t². The alignment lemma is pointwise on the fold equation. |
| §114, Quantization-T, Quantization-F, Quantization-poly | 2947 ComplexFold.local_fold, 3022 analytic_branches, 3092 physical, 3139 actual_tau, 3188 actual_taylor | Local analytic coordinate at any simple d, singularity factored by divided differences, analytic square-root inverse and both signs, exact Taylor recurrence and HasFPowerSeriesAt specialization. The simple lemma deduces the nonzero conditions from cos d=d. |
| §114, Quantization-unit, Quantization-lag | 2104 Inversion.change_variable, 2133 lagrange, 2291 lagrange_square, 2320 inverse_exists, 2554 FoldSeries.fold_exp, 2582 Realization.actual_traces, 2620 ratio_laurent, 2686 BranchClock, 2693 branch_clock | Full formal change of variable, inverse construction, binomial expansion, both Lagrange trace sums and product. The signed reciprocal-difference identity follows from the ratio and the first coefficient. |
| §114 and §115 clocks | 2772 Realization.formal_ode, 2795 paper_clocks, 2820 branch_unique, 2863 branch_111 | Uniform formal proof using branch definitions with no trace or denominator estimates supplied. Both systems exist and are unique. |
| §114 and §115 interpretation | 3302 Jets.compose, 3486 physical_coefficients, 3537 ordinary, 3565 ordinary_coefficients, 3883 ordinary_alignment | Analytic composition agrees with formal substitution. The fixed-pair and ordinary analytic germs have the scaled coefficient formulas at every order. The ordinary parameter, fixed point and one-step derivative agree with the scalar tower. |
| §§116–117 | 1908 Direct.all_orders, 1953 unique_clocks, 2052 tower_specialization, plus the later branch theorems | Uses the earlier binary argument and coefficient ring construction, now with actual specialization and interpretation. |

The real root's numerical enclosure and uniqueness in (0,1), the global dynamics, exhaustion of all neighboring periodic phenomena, the separate b-invariant and the example table remain outside this check. The parameter identity, clock unit and all-order identifications are separate named theorems, so their scopes can be inspected without relying on commentary.

