# Power grids and intervals

ThePrimeOrb.tex:159,167 puts Part V at §§52–71. Coverage.tsv lists all 81 Part V anchors plus the two §72 boundary anchors of Part VI, using verification/Anchors.tsv. Source lines refer to work/orb-integrated30/source in edition 8c0a563b1111f17ba8d343f4310eec0736c9bdf8. The text also contains two unlabelled sections.

* §66 Intervals.tex:691, Corollary 66.1 at line 704. Grids.lean:227 hinge proves the individual hinge identity with both endpoints and the full outside range, multiplied by n before weighting. Recover the displayed summand by multiplication by log p / n for n=p^l. Integration, uniform partial summation and run selection remain written arguments.
* §67 Intervals.tex:756. Calculation B checks finite data only.

## Receipts

Grids.lean imports only the Mathlib modules at lines 1–11. The Grids.lean names use OrbContinuous.Grids. Check with & .\L37\Check-SharedLean.ps1 -Source (Resolve-Path work/orb-lean30/Grids/Grids.lean). No extra ProjectLib. See Checks6.log:1–13 (exit 0, ten standard-axiom reports) for the complete final check and individual axiom reports. Checks5.log is a successful earlier eight-result run before the irrationality import and two additional proofs. Logs with success=False record discarded iterations. These are direct Lean 4.37 checks, with no claim of an independent loaded graph audit.

The square_indicator theorem uses all elements unequal to 1 with square 1 as the involutions. It counts left cosets fixed under the actual action via the equivalence between G and (G/H) × H. pairH has precisely the two elements 1 and a. The division-free normalization is equivalent because a group is nonempty. Nothing about Dedekind zeta or Chebotarev is assumed or proved by this identity.

The interval statements start from arbitrary nondecreasing upper-inclusive prefix functions of the split and three-cycle masses. The signed shell is defined as the difference at t and t/2. For actual prime powers the reader must identify that definition with the right limit of the paper's moving sum and supply the prefix representation. The stopping bounds include N=0, arbitrary errors by scale, and the exact unsimplified width before intersection. Limits.lean provides the uniform passage to limits and the absolute converse, as explained below.

## Prior-work triage

Consulted live437 stats for PrimeOrbGrid29 and searched involutions. Night prior searches included finite grid, involution and GridSeparation. Looked at Proofs/README.md and Proofs/Recovered-Lean.md. The historical GreenGrid.relative_test in work/lean-night/quaternion/forward/GreenGridRelative.lean:86 is a relative split-mass test. Its original five-report build.log and receipt.json live under work/lean-night/local/quaternion/GreenGridRelative-c6a42eb8dd46ba2b6a7d7292. The comparison uses observed and missed mass, rather than the exact exponent of signed power-grid prefixes. The similarly named work/orb-phase2-29/PrimeOrbGrid29.lean concerns integer approximation, and work/orb-librarian-cut29/OrbIntervals29.lean concerns cuts of a quadrilateral. No earlier theorem is imported here. An unmatched label is a limitation of this ledger, not a nonexistence result.

A and B refer to work/orb-integrated30/verification/CalculationsRerun.txt lines 1030–1036 and 1037–1047 respectively. The first reports power thresholds and numeric exponent checks. The second reports 184 cases and 1572 stopping depths. These are computational cross-checks only.

## Historical receipts inspected directly

Paths below are relative to work/orb-reader30/verification. These files are evidence from another project or version and do not enter the new proofs.

* cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean:41–72, estimates/GridSeparation.lean:46–69 and evidence/replay.log:1–7. FieldTarget.FiniteGrid.supplied_erh has an archived trust-zero replay with BODY_EQUAL and the three standard axioms. finite-grid-437/README.md:3–5 identifies the historical tensor argument. Separated is eventual uniform separation over a compact set with positive real part off 1/4. This is a different sampling criterion from the dyadic signed exponent in Theorem 53.1.
* cylinder-channels/comparison/source/OrbitAnalyticTurn.lean:72–75,97–100, evidence/lean-reports.txt:2431–2432. FieldTarget.OrbitAnalyticTurn.layer gives the difference of orders per degree under continuations. The specialized turn divides by two for that tower. This helps explain Eq. 269 but does not check the paper's reference determinant and general t−1 normalization.
* liu-cylinder/research/prime-orb/orb-arithmetic27/HorizonIntervals.lean:50–56 and its HorizonIntervals.log, all three standard reports. OrbArithmetic.Horizon.all_windows assumes a DigitPrime of size at least one million and controls dips outside a measurable exceptional set. It does not establish the fourth-power index claim at §60.
* prime-orb-phase2/reports/orb-librarian-cut29/OrbIntervals29.log records PrimeOrb.Intervals29.interval etc. Scope is the cut geometry described above.

## All-start limits for §65

Limits.lean imports Mathlib only (lines 1–4). Its Limits3.log records eight standard-axiom reports and exit 0. Use the same checker with Limits.lean in place of Grids.lean. Namespace OrbContinuous.AllStarts. The Upper convention (line 14) first fixes each positive slack and positive tolerance, then takes sufficiently large real x, then all real y between x^(17/30 + slack) and x. Upper f 0 is one-sided. Upper (magnitude f) 0 gives absolute little-o.

Upper.halve and contract (lines 36,59) prove that scaling (x,y) to (x/2,y/2) is valid after halving the fixed slack, and iterate the upper estimate to depth n before sending the remaining coefficient (1/2)^n to zero. This construction requires no estimate with a threshold uniform in n. Theorem minimum and fixed_depth (lines 162,177) give Proposition 65.1, with two-sided control of the contracted widths. Theorem one_sided and absolute_iff (lines 107,120) give both assertions of Proposition 65.2. Their inputs are monotone real prefixes E,Z for the latter proposition and the uniform quadratic estimate |2(E(I)+Z(I))−y|=o(y) for both. The signed shell is the exact prefix difference in the paper, with signed error S⁺(x)−S⁺(x+y). The quadratic input from Coss and the prime-power identification are outside this check. Equation 294 is used as a hypothesis in the one-sided result.

## Power-grid implications for §§53 and 55

Power.lean imports only Mathlib (lines 1–11). Power1.log records the final integrated check and ten standard-axiom reports. The preliminary checks Endpoint1.log and Dyadic1.log cover the components before integration. Their sources are retained as Endpoint.lean.txt and Dyadic.lean.txt to avoid duplicate module names. Namespace OrbContinuous.Endpoint uses the exact normalized row mean of the positive part of the prefix S, with m in [M,2M), and kappa uses q₂=(r+1)/d. OrbContinuous.Dyadic.Growth uses a positive implicit constant for each positive epsilon, on all sufficiently late dyadic rows.

* growth_iff L169 proves both directions between the power criterion and the upper bound on the real limsup for a nonnegative sequence when the normalized rate is bounded above eventually. strip_iff L189 specializes to exponent sα from (256) with s positive and any nonnegative threshold a. The identification of α as the supremum over the stated zeros and the analytic proof of (256) still need formalization.
* alternatives L230 proves the three-way equivalence of Theorem 55.1 including the logarithmic upper bound for **all** positive M, both sign alternatives, and the nonvanishing of the coefficient. It assumes positive degree and s, nonnegative α, irrational δ, an eventually bounded normalized rate, (256), and the drift (264) when α=0. No individual zero, prime-sum contour, or series expansion is supplied by this implication. In particular S is the prefix sequence input, not constructed here. The nonnegative integer r is the count of nonidentity involutions and m the central multiplicity to use at specialization.

