# Appendix B of the continuous edition • Proposition B.1

Source text `work/orb-integrated30/source/Theta.tex` at the edition specified in ../Work.md. The proposition label is `thetapole` (line 9). Proposition B.1 appears on pp. 266–267, with `thetaread` (435) and `thetamotion` (436). The new namespace is `OrbThetaFull30`. See Coverage.md separately for the earlier pair of checked modules. The full source reuses their proofs with a namespace change and an explicit natural-number binder in the panel list. Do not count the reused proofs twice.

## Scope

|Paper lines|Names in ThetaFull.lean|Content|
|---|---|---|
|17–28, 91–94|`mem_reps`, `initial_rows`, `card_large`, `rows_bound`, `coeff_growth`|Full integer level sets for both forms. The positive-level rows are the sum with multiplicities 1 and 2, and the difference. At level zero both coefficients are explicitly zero. All positive n satisfy the 2n bound. Up to 24 the count agrees with the original small rectangle. For larger n use the second coordinate and the sign of the completed square as an injection. No ideal-count assumption.|
|30–48|`folded_identity`, `mellin_entire`, `folded_mellin_eq`, `folded_analytic`, `analytic_reading`|The complex folded integral on the critical line equals the real reading in y, with exactly the rational pole correction. The cutoff Mellin transform is entire by decay. The two reflected powers and correction are analytic at the evaluated points. The quotient by the gamma multiplier defines the two explicit analytic rows there.|
|31–48|`level_sum`, `regroup`, `repr_add`, `gamma_normalization`, `lattice_integrable`, `folded_old`|Rearrangement between the centered lattice and the representation count with absolute convergence. Comparison with the two historical class integrals, including the factor two from Γℂ.|
|50–64|`compact_substitution`, `compact_tail`, `sample_motion`|The finite y integral becomes the compact x integral by substitution. The tail error for the reading is at most 3·10⁻¹⁴ + 10⁻²⁹. The derivative estimate needed for motion holds on [2,9].|
|66–94|`Panel.moments`, `Panel.total_variation`, `Panel.composite_error`, `quadrature`, `Quad.dot_rule`, `Quad.dot_panels`, `Quad.accurate`|Degree 15 Taylor subtraction, exact moments, absolute variation of signed weights and the complex derivative bound give total integration error ≤10⁻¹⁵. This weaker bound than the displayed product bound still leaves slack inside 10⁻¹². Includes all 256 panels and both endpoints per panel.|
|96–127|`Quad.close_of_cells`, `Cells.nodes`, `Nodes.checked`|Each of the eight tables contains 16 columns of 256 entries. The 16 entries per word are base-10²³ digits. Each entry has offset 2·10²¹ and scale 10²¹. One unit of absolute error per entry allows 256 per column. The column bounds, integer comparisons and analytic errors imply the eight reading enclosures and motion hypotheses.|
|129–end|`analytic_pole`, `orderrow_local`, `primary_transfer`, `germs`, `arithmetic_pole`|A zero of positive odd order n in the open interval, nonzero class row there, an analytic remainder after subtracting −n/(w−w₀), and simultaneous nonvanishing on both closed harmonic intervals. No assertion of uniqueness or simplicity.|

## Conditions that remain

`analytic_pole` takes only `Nodes` for the explicit Mellin rows. Each of the eight fields compares 16 computed real column sums to the fixed integers. The alternative input `Cells` uses 32,768 individual real bounds. These are transcendental inequalities. The external interval program CheckFull.py evaluates the actual tables in ThetaFull.lean with outward rounding to multiples of 10⁻⁸⁰. It computes the exponential by argument reduction and squaring, and cosines by repeated doubling. The input to each Taylor polynomial lies in [−1,1] with remainder at most 3/63!. Direct node evaluation avoids the angle recurrence used by the paper. The computation uses the alternating arctangent series, Machin's identity and the integer square root of 23·10¹⁶⁰. CheckFull.log reports every comparison passed, with worst column discrepancy at most 149 units. The integer program is separate evidence. It does not discharge `Nodes` in Lean.

`arithmetic_pole` also takes `ArithmeticGerms F D K`. These local identities use the original centered lattice combinations T and H and G(w)=23^(w/2)Γℂ(w). They are w(1−w)GF=w(1−w)T−3, GD=H and w(1−w)G³K=(w(1−w)T−3)H². In particular they do not assert analyticity, sign, vanishing, a derivative formula or a pole. The implied principal part is for −(3/2)F′/F+(1/2)K′/K. See Prior-Bridge.md and EarlierSHA.txt for the historical candidate specialization. No identification of the actual field functions by Poisson summation or import of that historical library is claimed here.

A separate route uses `halfPlane_pole`. Its `HalfPlane F D K` input asks for analyticity on the open first quadrant and, only at Re w>1, the identities GF=T−3/(w(1−w)), GD=H and K=FD². The germ around 2+i propagates by the identity theorem on the convex quadrant. This does not require assuming a formula on the target vertical line, or global continuation of any factor at w=0 or 1. The statements in CompletedProduct:141,151 are relevant to the first two assumptions. In particular the older base lemma at 141 is private.

### Specializing the continuation theorem

The `of_series` theorem separates the two Dedekind Dirichlet series from their analytic continuations. For an integration with work/price-publish23, use the witnesses of `DedekindZetaZeroFree.AbelianQuotient.zetaContinuation` (vendor/dedekind-zeta-zero-free/DedekindZetaZeroFree/LFunctions/Dedekind/HolomorphicContinuation.lean:12–14) separately for F23 and L23. They are differentiable off 1 and equal to NumberField.dedekindZeta only in Re w>1 in the statement. Use `discriminant23_classFactor_entire` and `discriminant23_classFactor_eq_classSeries` for k=1,2 in Discriminant23ClassLogDerivative.lean:30,44. DedekindDiscriminant23EulerProduct.lean:172 gives the product of the base series and these two class series. See AdditionalSHA.txt alongside EarlierSHA.txt. These provide a source-level route to `of_series`. The private completed-base formula, identification of oldGamma, oldTotal, oldCharacter with the historical definitions and import verification still have to be supplied before claiming application to the fields.

The private lemma at CompletedProduct:141 is avoidable in a future integration. Use `hasMellin_mixedThetaPair` at vendor/dedekind-zeta-zero-free/DedekindZetaZeroFree/LFunctions/Dedekind/MixedThetaPairMellin.lean:46 and compare with the pair's own Mellin identity as on CompletedProduct:176–179. Its Λ equals Λ₀ minus f₀/(w(1−w)) by the self-dual constants (CompletedProduct:125–133 and Theta/Inversion/MixedPairGlobalSelfDuality.lean, `mixedThetaPair_global_g₀_eq_f₀`). The public continued-base formula at CompletedProduct:195 then gives the desired base identity on canceling w(1−w). This algebraic route is a source comparison only.



## Skipping the last 16 panels

At x in [15/4,4], exp x ≥ 42.4 so α exp x ≥ 55. The absolute value of the scaled compact integrand is ≤ 1/16 uniformly in t. Theorems `high_node`, `Quad.omit_last_block` and `Early.nodes` allow testing only the first 240 contributions against each original, unchanged full integer column with tolerance 255. CheckShort.py and CheckShort.log independently verify these shorter comparisons, with 30,720 node evaluations. This skips computing the last 2,048 real samples if proving column enclosures directly. It does not identify their individual rounded digits.

## Verification

Lean 4.37.0, pinned stable Mathlib only. Imports are at the head of ThetaFull.lean. The accepted command was L37/Check-SharedLean.ps1 -Source with the full path to ThetaFull.lean. See ThetaFull-5.log and AxiomsFull.txt for 122 axiom reports and the check status. Locator.tsv gives each public theorem name, line, declaration header and reported axioms. Assemble.py is optional for reconstruction. The single file contains all proof text. Earlier unsuccessful runs are diagnostics. No transitive historical audit is represented.

The following list gives locations of the additions in the exact combined source in ReceiptsFull.txt. For the complete theorem index see Locator.tsv.

* 3385  `wi`
* 3390  `weight`
* 3392  `moments`
* 3396  `total_variation`
* 3403  `monomial`
* 3417  `evaluate`
* 3420  `polynomial`
* 3433  `approx`
* 3436  `exact_approx`
* 3448  `maj`
* 3450  `remainder`
* 3467  `panel_error`
* 3504  `composite_error`
* 3523  `iterated_real`
* 3554  `radius`
* 3556  `reps`
* 3560  `mem_reps`
* 3583  `rows`
* 3590  `initial_rows`
* 3597  `card_large`
* 3641  `rows_bound`
* 3669  `primary`
* 3671  `orderrow_at`
* 3682  `orderrow_local`
* 3701  `primary_transfer`
* 3730  `compact_substitution`
* 3762  `coefficient`
* 3765  `coeff_growth`
* 3774  `sampleReading`
* 3776  `sample_motion`
* 3783  `compact`
* 3787  `compact_eq`
* 3799  `compact_tail`
* 3812  `compact_re`
* 3841  `thetaSeries`
* 3844  `foldedMellin`
* 3850  `axis_wave`
* 3872  `axis_divisor`
* 3889  `folded_identity`
* 3909  `reading_of_mellin`
* 3928  `spike`
* 3931  `cutoff`
* 3936  `spike_majorant`
* 3954  `series_decay`
* 3967  `series_int`
* 3987  `cutoff_top`
* 3995  `cutoff_bottom`
* 4003  `mellin_entire`
* 4007  `mellin_int`
* 4026  `folded_mellin_eq`
* 4051  `folded_analytic`
* 4064  `analyticRow`
* 4067  `analytic_reading`
* 4091  `lattice`
* 4094  `repCount`
* 4096  `count_growth`
* 4105  `levelTerm`
* 4110  `level_row`
* 4123  `level_sum`
* 4135  `level_point`
* 4163  `regroup`
* 4186  `gamma_normalization`
* 4207  `repr_add`
* 4226  `latticeWeight`
* 4229  `oldFold`
* 4232  `lattice_integrable`
* 4242  `folded_old`
* 4274  `quadrature`
* 4287  `dot_rule`
* 4294  `panel_sum`
* 4303  `dot_panels`
* 4315  `accurate`
* 4341  `Nodes`
* 4351  `Nodes.checked`
* 4360  `analytic_pole`
* 4377  `block`
* 4382  `blocks`
* 4386  `join_digit`
* 4393  `block_bound`
* 4404  `blocks_bound`
* 4420  `cells`
* 4424  `close_of_cells`
* 4447  `Cells`
* 4457  `Cells.nodes`
* 4475  `oldGamma`
* 4476  `oldTotal`
* 4477  `oldCharacter`
* 4482  `ArithmeticGerms`
* 4490  `germs`
* 4525  `arithmetic_pole`
* 4557  `high_node`
* 4598  `omit_last_block`
* 4624  `early`
* 4629  `close_of_early`
* 4645  `Early`
* 4655  `Early.nodes`
* 4673  `quarter`
* 4675  `quarter_open`
* 4679  `axis_quarter`
* 4683  `quarter_transfer`
* 4696  `quarter_completion`
* 4713  `quarter_reading`
* 4730  `HalfPlane`
* 4738  `halfPlane_pole`
* 4786  `of_series`
