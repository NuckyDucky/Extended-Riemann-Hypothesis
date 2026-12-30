# Appendix B, Proposition B.1

The text is `work/orb-integrated30/source/Theta.tex` at the public edition identified by `../Work.md`, pp. 266–267. Equation (435) is `thetaread`, (436) is `thetamotion`. All new declarations below are in `OrbTheta30`. Lean 4.37.0 with the pinned Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a was invoked only through L37/Check-SharedLean.ps1 -Source. The logs include the exit status and #print axioms. Only the successful runs listed here are evidence.

## Checked pieces

The main self-contained source is Theta.lean. ThetaTail.lean separately checks the two infinite integral estimates. The component source names below are the filenames used during the earlier individual checks. The exact component texts are retained as ThetaData-checked.txt, ThetaAnalysis-checked.txt and ThetaGrids-checked.txt. Their successful logs refer to those preserved texts.

* `ThetaData.lean` imports Mathlib.Tactic.Linarith, NormNum, Push. See `ThetaData-2.log`. Lines 12–32 prove both form inequalities and the complete search bounds for pairs giving a value at most 24. Lines 34–50 define the counts on the integer square and check all 24 coefficient pairs. Lines 52–68 check the sixteen cleared polynomial moment identities with common denominator 661263482880, including the mesh factor 960. See Theta.tex lines 18–28 and 86–96. These are kernel reductions and exact inequalities, without the use of external decision procedures.
* `ThetaAnalysis.lean` imports listed on lines 1–17, see `ThetaAnalysis-3.log`. Lines 26–145 prove the numerical bounds on 2π/√23, both geometric tails, the derivative majorant, the lower bound for the disk decay, the rational-exponential expression obtained by summing 2n exp(−2n/3) and the combined error budget. These address Theta.tex lines 49–84. They evaluate the majorants. The estimates relating the omitted integrals, the real derivative and interpolation error to these majorants are separate mathematical steps.
* `odd_crossing`, ThetaAnalysis.lean:161, obtains an interior zero of finite odd analytic order from strict endpoint signs. Its proof uses the supremum of the negative region. It needs no simplicity, isolated-root list or uniqueness premise.
* `movement`, `propagate`, `endpoints`, `positive_on_base`, `double_interval`, `triple_interval`, ThetaAnalysis.lean:244–322, prove the strict table bounds and positivity of the D₃ reading on the original interval under the sample enclosures and a derivative bound of two on [2,9]. Each sample allows a 10⁻¹³-wide enclosure followed by absolute error 10⁻¹². The positions use the exact endpoints in Proposition B.1. See Theta.tex lines 98–140.
* `axis_analytic`, `order_bridge` and `pole_expansion`, ThetaAnalysis.lean:339–403, identify the vanishing order of a real completed reading with that of its analytic factor, then exhibit the analytic remainder of the difference of logarithmic derivatives. `completion_unit` at line 418 proves the actual multiplier α^(−s)Γ(s) is an analytic unit along the whole critical line.
* `theta_transfer` uses the local identity (435) as a hypothesis in the form `Reading` for both analytic factors and the input enclosures `Input`. It proves the odd order, the negative principal part −n/(s−s₀) with analytic remainder on a punctured neighborhood, and nonvanishing of both factors everywhere on 2I and 3I. The factors F and D are variables for ζ_F and D₃. This formulation does not introduce a pole as a hypothesis.

## Limits

These checks do not yet prove the complete unconditional arithmetic proposition. To specialize the analytic transfer to the two prescribed number-theoretic functions one still needs their completion identities, analyticity and the identification of the paper's combination with the difference of logarithmic derivatives. The Poisson and Mellin argument, Euler-factor ideal bounds, numerical integrand enclosures and the integrated panel interpolation error remain separate from the formal evaluation of the constants. For the actual folded integral estimates under coefficient growth see ThetaTail.lean below. In particular a small majorant by itself does not identify or bound an arbitrary integral.

## Prior evidence and method

I consulted the Lean research engine start guide, local project stats for Theta (theta-4ca48a5d43), Night prior for thetapole, Proofs/README.md, Proofs/Recovered-Lean.md, the earlier script and its saved output at work/tensor-audit29/Theta-check.log. The low-strip result mentioned in Recovered-Lean.md:24 is for |Im s|≤7/6. The interval of interest lies strictly above it. I used Mathlib.Analysis.Analytic.Order, the isolated-zero results, Mathlib's Gamma derivative/nonvanishing results and logarithmic-derivative identities. Earlier records and source discovery are distinct from the new local Lean checks. There is no claim of a full independent replay of dependencies. Historical failed runs and intermediate draft text are retained for traceability.

## Exact signed quadrature for the supplied digits

`ThetaGrids.lean` (imports Mathlib.Tactic.NormNum, Linarith and Positivity), `ThetaGrids-1.log`, lines 13–44 and 320, 598, 876, 1154, 1432, 1710, 1988, 2266. All eight `Quad.exact...` statements use `decide +kernel` and report only propext. The data are sixteen columns of sixteen chunks per row, each chunk describing sixteen integrand samples. Each row thus includes all 4,096 entries with shared endpoints repeated. The kernel extracts the base-10²³ digits and removes the offset 2·10²¹. It includes the common denominator 661263482880, the signed integer Newton–Cotes weights, a rounding budget of 256 times their absolute sum and the rational corrective term 2A·10¹⁶/(4t²+10¹⁶) for integer height numerator t.

`Pack.py` and `Pack.log` document the preparation of these inputs. Run the script from this directory with Python -B. It uses the edition's unmodified checks/ThetaCertificate.py at SHA256 abe8dc231237045f10a8765c565f85472e3aefc9029a1eccc7dc7360b1230e4b, checks each original fixed-point interval lies within the unit cell of its scaled digit, and emits the 8 tables and proposed bounds as Grids.txt. Prepending QuadHeader.txt and appending end OrbTheta30.Quad gives the Lean source. The exported data are inputs to arithmetic checks in Lean. The exponential and trigonometric approximations used to produce them are external numerical evidence, not axioms of the arithmetic results.

## How the analytic transfer and integer sums connect

Read the combined source in this order.

1. `Quad.integrand` specifies the two 24-term real integrands using the enumerated forms, α and the scaled height. `Quad.panels` evaluates them at the 4,096 actual panel/node positions, collecting the j-th nodes before weighting. No nodes lie outside [0,4].
2. `Quad.Close` is the outstanding column enclosure at scale 10²¹. The allowable discrepancy is 256 units per column. The integer arithmetic theorem `Quad.error_propagation` yields the weighted error bound for signed weights. `Quad.numerical_sound` clears positive denominators to turn the eight exact integer checks into real intervals.
3. `Quad.Accurate` couples those column enclosures with the independent integral truncation error ≤10⁻¹² for the true 24-term interpolant. `Quad.to_input` combines the eight instances and two derivative bounds into the hypotheses accepted by `theta_transfer`. These statements do not assume a zero, an odd order, a Laurent coefficient, or exclusions of harmonics.
4. `theta_transfer` uses `Reading` for the complex analytic identity and `Input` for the real samples. The residue conclusion is given as an analytic remainder identity near the point, valid off the point, with principal part −n/(s−s₀), 0 < n odd.

## Index in the consolidated source

Theta.lean imports the twenty pinned Mathlib modules on lines 1–20 directly. No private project libraries are used. Its public theorem names correspond to the component files above, now on the following lines.

| Paper passage | Theta.lean | Content |
|---|---|---|
| 18–28, 86–96 | 526–588 | q₀, q₁, search_complete, coefficient_table, moments |
| 49–84 | 29–154 | alpha_gt to aggregate_error |
| 68–80 | 2988–3079 | trunc, cosine_growth, trunc_disk, trunc_derivative. These bounds apply to the actual complex 24-term function uniformly on the stated disks when the coefficients satisfy the stated growth through 24. The Cauchy estimate is for its complex iterated derivative. |
| 98–115 | 602–2856 | Quad.check and all eight exact integer certificates |
| 98–130 | 2865–2979 | Quad.Close, error_propagation, numerical_sound, integrand, panels, Accurate, to_sample, to_input |
| 113–137 | 221–325 | Motion, Sample, Input, propagation of table enclosures |
| 134–142 | 164–214, 340–513 | odd_crossing, order_bridge, pole_expansion, completion_unit and theta_transfer |

For an independent check of all the grid numerals in Theta.lean run Python -B CheckNodes.py in this directory. See CheckNodes-final.log. This separate interval calculation uses a 10⁻⁸⁰ scale, direct rational coordinates, a Taylor remainder 3/63! and angle doubling. It checks every signed digit from the Lean text, including the duplicated panel endpoints. The largest upper bound on a column discrepancy is 149 out of 256 units. This external check does not supply a kernel proof of Quad.Close.

## Accepted file and evidence

Theta.lean at SHA-256 a325bb9e1902cb7c606128e0ed6c7bd619c02d74e4aabde78bbe9379bf6ff792 passed the shared checker (Theta-3.log, exit 0) with no warnings. All 43 public theorem reports are in Axioms.txt. The list uses at most propext, Classical.choice and Quot.sound. In particular, the moments and all eight exact grid checks require only propext. The exact final-source independent replay of CheckNodes.py passed in CheckNodes-final.log. Quadrature.md records one shorter mathematical route for the panel error estimate and its scope.


## Integral estimates in the folded variable

ThetaTail.lean uses only the Mathlib imports on lines 1–12. The function readingIntegral at line 200 is the right side of (435) expressed in the variable y=exp x. The real parameter a represents α. Specialize to a=2π/√23 and A=3 or 0, with real coefficients satisfying |c n| ≤ 2n for positive n.

* log_weight (18), envelope_integrals (28), folded_aux (62). The series of integrals of the exponential majorants sums explicitly for every a>0, including all (u,m) in the proof. The auxiliary result gives absolutely convergent termwise integration under any measurable real weight bounded by one on (u,∞).
* derivative_weight (112), wave_bound (135), wave_diff (141). These establish the hypotheses for cos(t log y)/√y and its exact derivative in t.
* folded_deriv (145) proves differentiability by domination for each integral followed by summation of the derivatives. folded_motion (203) adds the rational pole correction and gives the first inequality of (436) at every t>0. Theta.lean:97 evaluates this majorant at α for every t≥2. Motion-link.txt describes the specialization to the Motion hypothesis and is not an independently checked module.
* folded_truncation (236) bounds the difference between the infinite folded integral and the actual 24-term sum of interval integrals from 1 to exp 4 by the two geometric tails. Theta.lean:61,75 evaluate these two constants.

The identification of these folded integrals with the two completed factors, the proof of the coefficient growth for all n in both arithmetic rows, the change of variables on the compact remainder and the integrated interpolation error for the panels remain separate obligations. Margins.py and Margins.log give the integer grid margins in units of 10⁻¹⁸ before the analytic pad.


ThetaTail.lean passed the shared checker in ThetaTail-2.log with exit 0 and no warnings. Its nine public theorem reports appear in TailAxioms.txt. The two standalone checks cover 52 public theorems. The files have disjoint names and neither imports the other. Receipts.txt lists their hashes with the successful logs. Variable-link.txt is only a draft for the compact change of variables. Earlier logs with nonzero exits and all draft snippets are excluded from the accepted checks.
