# Part III §§29–31

Scope follows Statements.tsv and the three TeX source files on the integrated edition. Each entry below describes a component. A full numbered result requires the suppliers stated below. For the exact run status see Evidence. The 4.37.0 shared preflight and single-file checks use only Check-SharedLean.ps1. Initial lookup included Lean Research Engine guidance, the prior index under fortyseven and the discriminant-23 cubic root trace. Earlier results and old conditional sharp bounds are separate from these checks.

## AllWindows.tex

* 29.1 windows (10–29). The paper assumes no pole for β < Re s < 1, 1/2 ≤ β < 1. Its finite family lies in [−R,r], r ≤ R, 0 < hᵢ ≤ 1, nonnegative weights and overlap ≤ 1 almost everywhere. PrimeOrb.Windows.weighted is the pointwise weighted Cauchy estimate. simultaneous tests the dual inequality at (S̄ᵢ−A)/log²(2/hᵢ), giving the simultaneous squared bound with the same loss. Still required are the passage from the pole condition to Dual with loss O_{κ,K}(Z(r)^(−2κ)) uniform in q,J, and the individual h > 1 bound.
* 29.2 arbitrarygain (129–142). At d = r−R, gain uses either explicit non-strict test with its corresponding integral estimate, positive parameters and A < Q. It yields strict comparison at Q+6b/(MU). interior supplies a point in the open interval for an interval-integrable function. worst_test and worst_square take both tests at r=R and h=a to all a ≤ h ≤ 1, r ≤ R. Missing are the actual analytic estimates for log b ≥ T₀ with constants uniform as stated.
* 29.3 slidingbest (178–194). sliding sums the unit-square hypothesis at Y through Y+n−1 with the exact geometric constant for each natural n. weighted_core integrates the weighted arithmetic-geometric mean inequality on a measurable set. The supremum over all measurable nonnegative f and sets of measure ≤ Q for every D,Q > 0, including the sharp piecewise factor √Q for Q ≤ 1 or 2−exp(−(Q−1)/2) for Q ≥ 1, still needs the optimized integrals, passage to infinite tails and sharpness.
* 29.4 jointbad (244–259). charge uses Dual and point_charge uses an integral square bound on a measurable bad set with stated integrability. Failure includes equality and permits each positive Uᵢ or pointwise U(x). The factor is loss/(6b/M)² in each case. The β=1/2 analytic input giving O_K(b^(−100)exp(r−R)), with additional log²(2+n) in the point case, remains required.
* 29.5 onewindow (316–325). cover proves eventual coverage of every large real t by [λ₀ m Q,(λ₀+2)m Q−1] with m above any prescribed N, for positive λ₀ and Q=log q. The equivalence for one fixed q>1, J≥100000, b=q^m and contiguous core, with positive part bounded by O_{q,J}(1/(Mb^49)) uniformly on 1−R ≤ r ≤ R for all sufficiently large m, needs both analytic implications.

## DensityWindows.tex

* 30.1 unconditional (18–41). density_exponents gives strict intermediate exponents at 0 < δ < 2d/5 for d=2 and d=1. local_error normalizes three explicit-formula errors for every h,a>0 under D ≤ t/2 and D+log(1/a) ≤ t. dyadic supplies a scale for 0<h≤1. The theorem requires constants C,c₁,t₀>0 depending only on δ and the fields, all t=log Z(r)≥t₀, exp(−δt)≤a≤1 and all cores and intervals in [−R,r] with h>0. The uniform min(1,max(h,a)) bound and local maximal square integral for δ<4/5, and supremum for δ<2/5, still need density, maximal and transfer estimates.

## SharpWindows.tex

* 31.1 alltails (8–20). contact and all_tails use the exact primitive of an integrable function. Given a near return, an upper bound, separation of a distant tail, a uniform approximation and exact translation, one u in [0,L) works for every 0<h≤r+R, −R<r≤R, with constant (m/4)exp(−L/2) multiplying exp(−t/2)(1−exp(−h/2)). Here m bounds F and t=log Z(r). Missing are those analytic suppliers and an admissible two-interval band/core for each r, uniformly for every J≥100000 and every admissible b≥b₀(q) at each fixed q>1 under no poles for 1/2<Re s<1.
* 31.2 fortyseven (42–44). PrimeOrb.Continuous.SmallPowers uses actual discriminant-23 coefficients. The earlier checked picked and fortyseven give the eleven contributions at 2,4,16,32,3,9,13,29,31,41,47 and a strict lower bound 65.69 for the sum from 1 through 47. reflection_gap gives the numeric comparison with b>−15/2 and exp(v)<48. To prove the spectral supremum at d=1/250 requires the reflection identity, constant estimate and boundedness of F.
* 31.3 persistence (260–271). persist turns one tail estimate into a neighborhood estimate with a modulus hypothesis. Missing are the modulus at radius ε_q/(1+log Z(r))⁴ (including the closed endpoints inside [−R,R]), the uniform positive ε_q and the measure lower bound ≫_q R for a single fixed core per scale with both conclusions.

## Evidence

Powers30.lean SHA256 c6d03c831cdd929c5f35470c2f3491fb4ec43f94646fe01bd8a10a3275c6ebab, Powers30-4.log exit 0, eight standard axiom reports. Imports TurnFront, Discriminant23CubicRootTrace and Mathlib.Analysis.Complex.ExponentialBounds with project_libs in ../Intervals/Front.json order. For integration reuse the existing PrimeOrb.Continuous coefficient block, then include the new material starting at line 45, inside that namespace. In SmallPowers the declarations tag_of_no_root (51), picked (93), log_bound (122), fortyseven (129), reflection_gap (135), no_tag_of_root (154), complete (166), positive_witness (222) include the **exact** equality for the full 1..47 sum, 3 log(2⁴·3²·13·29·31·41·47), and a positive witness for width 1/250 assuming the local integrated reflection formula and b>−15/2. The chosen left endpoint is −log 48 + 1/250. These are single-file Lean checks with no independent dependency graph audit.

Windows30.lean SHA256 905794752722a124256f0abead5dda5a28d592bc3d6648ccfa5b1bb52f876d71, Windows30-3.log exit 0 with 20 standard axiom reports. Mathlib only. Imports Analysis.SpecialFunctions.Log.Basic, MeasureTheory.Integral.DominatedConvergence, Tactic.FieldSimp, Tactic.Linarith, Analysis.Real.Pi.Bounds and Analysis.Complex.ExponentialBounds. All names below use PrimeOrb.Windows.

| Statement | Source lines and checked components |
| --- | --- |
| 29.1 | weighted 21, simultaneous 42, short 453 (singleton bound to individual)  |
| 29.2 | interior 92, gain 107, worst_test 357, worst_square 438 |
| 29.3 | sliding 318, weighted_core 338 |
| 29.4 | charge 63, point_charge 375 |
| 29.5 | cover 135 |
| 30.1 | density_exponents 155, local_error 171, dyadic 183 |
| 31.1 | contact 207, all_tails 227 |
| 31.2 | constant_bound 395 proves the numerical B₀ inequality from K ≥ 0, L ≥ 1/2, L′ ≤ 5/e with the paper's formula. The analytic identities and those hypotheses remain to be supplied. |
| 31.3 | persist 285, contact_measure 412. For a finite measurable set E and p,c,C>0, mass ≥ cp and energy ≤ Cp² imply volume(E) ≥ c²/C. Obtaining the mass from the envelope and controlling the discarded set still require analysis. |

