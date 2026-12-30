# §§95–110 • continuous edition 8c0a563b

**Current results.** See Part VII arithmetic extension at the end, Verified.json, AllDeclarations.tsv and AllEquations.tsv for all 116 checks. The original five-file account below is preserved for comparison.

Sources in ../../orb-integrated30/source. Numbers and labels from verification/Anchors.tsv, with the unlabelled proposition restored from Composite.tex:792. The actual Part VII ends at §105. Hidden.tex opens Part VIII. “Unverified” below describes this check only. Two extensions use the checked original modules here via their pinned capture directories. The remaining imports are Mathlib.

## Part VII initial pass

Use namespace OrbComposite30 in Composite30.lean (Mathlib imports 1–5). Composite30-2.log is the accepted 4.37.0 run with seven axiom reports. Composite30-1.log is a superseded failed attempt.

| Paper reference | Coverage and dependencies |
|---|---|
| SquareWeight.tex:42 95.1 thm:half | Partial. drift:10 combines independent bounded full-weight and square-difference errors at t=s log(m+1) to prove the exact error E+F for (1/2−τ)Γ(1−2δ/3)t. half:17 specializes to two-sided boundedness. unique:23 proves the drift coefficient vanishes only at 1/2 for Γ>0 and δ<1. The full-reading estimate under α=0 and the unconditional square asymptotic are inputs. Area cancellation, smoothness, grid estimates, higher powers, both exponents and the global equivalence remain unverified. |
| SquareWeight.tex:88 95.2 cor:import | Unverified. Needs the zero-location hypothesis for L and Q, drift and class results, plus 95.1. |
| SquareWeight.tex:116 96.1 cor:last | Partial. See interpolate below. Requires cumulative integral, grid quadrature, within-cell estimates and dyadic equivalence. |
| Composite.tex:40 97.1 Composite-th:main | Unverified. Conditional on the external inequality at two positions with common q,Q,C₀. §101:388–474 derives the positive average then applies 100.1. No external theorem imported. |
| Composite.tex:54 97.2 Composite-th:second | Unverified. Either sign on one unbounded sequence for the product band, independent of the cited two-position inequality in the text. Cutoff transforms and the mode argument were not checked. |
| Composite.tex:139 98.1 Composite-lem:exact | Partial. square:30 proves the corrected contribution to P−A at p² from the local coefficient identity with w=Φ/p. It uses log(p²)=2 log p. Local field identities, full decomposition and uniform estimates remain unverified. |
| Composite.tex:186 99.1 Composite-th:cofactor | Partial. small:40 proves p<RX/2<X and k^15<R^15 X²H from pk<RX, k≥2, R∈(0,2) and k^13≤R^13 p²H, H>0. Use H=(1+log p)^(4+ε). The conversion from Yp, p to X in H, eventual k<p, uniform summation and κ logarithm remain unverified. |
| Composite.tex:200 99.2 Composite-lem:lattice | Unverified Mellin limit and O(Y^(-13/4)) estimate. |
| Composite.tex:266 100.1 Composite-prop:transfer | Unverified one-sided compact test with zero-free Mellin transform to uniform absolute bound. |
| Composite.tex:372 100.2 Composite-cor:sign | Partial. sign:64 proves κ<−1/4 assuming z=ζ(1/2)<0, L=L(1/2,χ)<4, C=D_C(1/2)>0 and 0<δ<3/4 with D_A=zL substituted. See the extension below for δ and the finite majorant. The remaining field estimates and the growth consequence via 99.1 remain unverified. |
| Composite.tex:496 102.1 Composite-th:mean | Unverified signed mean and its constant. |
| Composite.tex:558 103.1 Composite-lem:short | Unverified averaging, uniform cutoff truncation and bounded error. |
| Composite.tex:604 103.2 Composite-th:rows | Unverified both signs, growth rate and subsequence equivalence. |
| Composite.tex:705 104.1 Composite-th:band | Unverified weighted band mean and absolute-average criteria. The numerical inequality uses 100.2. |
| Composite.tex:756 104.2 Composite-th:runs | Partial. See runs_from_derivative below. Fixed-field prime estimates, derivative estimate and the point supplied by averaging remain unverified. |
| Composite.tex:792 §105 unlabelled proposition Composite-eq:trace | Partial. trace:56 derives the formula from multiplicativity and the three simultaneous (A,C,χ,ω) cases for r=r₀(pk), a=r₀(k), b=r₁(k). Frobenius classification, elliptic point parity, trace approximation degree and remaining estimate are unverified. |

## Part VIII, Hidden.tex

Use namespace OrbHidden30 in Hidden30.lean (Mathlib imports 1–5). The map index n represents the paper's level n+1, and tower f z n is level n itself. principal n = (−1)^n L, equal to (−1)^(n+2)L. retained n = (2n+1)L.

| Paper reference | Coverage and dependencies |
|---|---|
| Hidden.tex:24 106.1 Hidden-main | Checked in components. diff:19, ratio:35 and bases:40 cover every positive level, with ratio at a common arbitrary complex exponent. seed:51 proves both first values and the ratio at level two. no_limit:63 rules out any complex limit for every seed by extracting the two parity limits and excluding both roots of p²=1. No hypothesis of boundedness or periodicity. |
| Hidden.tex:44 §107 Hidden-pair | Partial. decouple:90 proves the exact two-step identity for arbitrary complex parameter and inputs. The extensions below handle conjugacy, parity identification, a common-limit obstruction, Dottie boundary and Willans. The external Baker–Rippon criterion remains outside this check. |
| Hidden.tex:128 108.1 Hidden-step | All four displayed identities checked together by retained_step:150 for every n+1, every complex seed and every integer q. No principal interval selection is required. derivative:94, distortion:106, step:144 prove the chain rule and norm product for arbitrary logarithms. retained_eq:114 and norm_retained:119 give the imaginary logarithm and positive angle. digits:123, polar:128 and decimal:140 give the logarithmic magnitude and polar representation for every integer q, including any principal reduction. The subsequent parameter transformation is separate. |
| Hidden.tex:194 109.1 Hidden-digits | Partial, see the rounding transfer below. The calculation record ../../orb-integrated30/verification/CalculationsRerun.txt mentions Iteration Hidden/Check.py. The lemma digits above is a logarithm identity and provides no certified digit enclosures. |
| Hidden.tex:251 §110 Hidden-near | The extension below proves the Taylor estimate. Decimal enclosures and eight comparisons remain unverified. No claim about the limit of the retained orbit. |

## Extensions

### §107, Willans formula

Willans30.lean uses Mathlib only, imports lines 1–6. Willans30-3.log, six reports. In namespace OrbWillans30, phase:120 proves the squared norm identity and the criterion for ratio one via sin t=0. detector:16 gives the cosine-squared floor for every positive j via Wilson, including j=1. cumulative:57 sums it over j=1,…,m for m≥1. cutoff:69 uses Bertrand at consecutive primes. term:78 proves the real-root floor equals the indicator m<p. willans:104 proves the full outer sum for every n:ℕ where the paper index is n+1 and Lean uses nth Nat.Prime n. The sum ranges over m+1 with m=0,…,2^(n+1)−1. The phase substitutions into the Euler identity after the displayed formula are not separate declarations.

### §§107,109–110, orbit identities

Orbit30.lean imports Hidden30 via the SHA-verified checker directory and Mathlib (lines 1–4). In namespace OrbHidden30, conj_pair:16 proves conjugacy for conj(a)=−a, parity:22 identifies the principal subsequences at seed 1, and no_pair_limit:34 excludes convergence of both fixed-outer entries to one common complex number. It makes no assertion excluding convergence to two different numbers. boundary:51 computes the unit parameter and its image from cos d=d. Orbit30-4.log has fourteen clean reports. strict_angle:214 gives strict monotonicity on ℝ for u↦u+r sin u whenever 0≤r≤1. unique_boundary_angle:238 gives the unique solution u=π/2−d at r=1. interior_ray:174 and interior_radius:204 give r exp(−r cos u)<exp(−sin d) for every 0<r<1 and 0<u<π/2 satisfying u+r sin u=π/2, assuming d>0 and cos d=d. The proof compares angles and uses log r<r−1 directly. It does not require a differentiable choice of u(r), and does not prove the displayed implicit derivative, existence of interior solutions or the external convergence criterion.

Section 109 is partial. next_level:115 gives both the next scaled log magnitude and next unreduced turns, for every seed and turn reduction. turn_digits:69 proves the rounding estimate. eighth_count:144 specializes to the actual level-seven retained value from 1 and proves 10^J<|q₈|<10^(J+1) from the displayed normalized-cosine enclosure (6.248,6.249) and the half-turn rounding bound. It works for every natural J with these hypotheses. The numerical enclosure for J=floor d₇, q₇ sign and digit bounds, and the three decimal inequalities need separate numerical certification.

Section 110 is partial. remainder:80 compares the exponential tail after order one with (1/2)‖x‖²exp‖x‖ for every complex x. near_return:95 specializes this bound to the exact P₇ and P₈, with r=(π/2)‖P₇‖, and same_log:110 proves the eight-step equality of logarithms at all levels. No small-radius assumption is used.

### §§95–104, finite arguments

Transfer30.lean imports Composite30 via the SHA-verified checker directory and Mathlib (lines 1–5). Namespace OrbComposite30.

- §95 grid:12 proves the sampled readings are bounded in absolute value iff τ=1/2, from both full and square estimates with uniform error constants for all m:ℕ, Γ>0, δ<1 and s>0. It uses unboundedness of log(m+1) for the converse. The inclusion of m=0 is an extra harmless finite index when the readings at zero are set to zero and the error bounds are nonnegative. It makes no independent assertion that the hypotheses hold for the paper sums.
- §96 interpolate:44 proves equivalence of the upper integer bound and real absolute bound from endpoint quadrature, bounded within-cell oscillation, and an upper-to-absolute implication for S. Here cells start at n+1 for n:ℕ. The finite starting cell can be included by enlarging constants. It does not establish the sampled implication itself.
- §100 dottie_upper:120 proves δ<3/4 from cos δ=δ and 0<δ<1. first_five:129 proves the five-term reciprocal-square-root majorant is <4. sign_from_series:141 then uses only the field signs and L≤the five-term majorant as analytic inputs in addition to the fixed point and interval. Partial summation and residue-class bounds on L remain outside this check.
- §104 run:70 proves the block geometry with arbitrary length parameter r>0 given Y−X≥4r. runs_from_derivative:98 uses differentiability, a derivative bound L for P, one accurate point (error E), and a uniform perturbation between C−c and P−c₀ (error F). It obtains floor r consecutive integer values with error ≤E+2rL+F, including the choice of which side of the good point is long enough. This step does not supply the analytic estimates, a good point, or the asymptotic substitutions.

## Discovery scope

Lean engine start and live437 RateAnalytic snapshot 6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35. Queries cofactor, halfWeight, squareCorrection and hidden. Loaded OrbArithmetic.Tower.Paid.square:45 (3395261) involves a number field, DigitPrime and scales. It was not used as the correction identity. Night prior searches for small cofactor and principalTower, Proofs/README.md, Proofs/Recovered-Lean.md and direct source searches including work/orb-reader30 found no exact supplier verified for these statements. Hits for matrix minors, Gaussian norm divisors and the Dirichlet zero-line cofactors have different objects. No assertion of novelty. No project graph or historical independent replay claim. A second prior search covered Willans. The extension uses the Mathlib Wilson and Bertrand results.

## Check records

**49 accepted declarations across five files.** FinalReceipts.json records the source SHA, checker receipt path, artifact hashes, import directories and exact accepted logs. Declarations.tsv maps each declaration to its paper section or theorem, line and log. Validate.ps1 checks hashes, exact original import directories, log cleanliness, exit status and one standard axiom report per theorem. Use logs Composite30-2.log (7), Hidden30-6.log (15), Willans30-3.log (6), Orbit30-4.log (14), Transfer30-3.log (7). Earlier runs are superseded.

The original sources Composite30.lean and Hidden30.lean correspond to Composite30-2.log and Hidden30-6.log respectively. Both exit 0, with 7+15 distinct standard axiom reports, no warnings. Count these once. Earlier attempts and the successful run 5 do not contribute additional results.

Equations.tsv lists all 33 equation anchors in scope. Preflight.log records the Lean release and pinned library check. Hidden30-5.log records 14 successful reports with only propext, Classical.choice and Quot.sound. Hidden30-5.source.txt is a reconstruction of that version from the later source by reversing the addition of the combined theorem and restoring the unused tactic. The warning at line 138 of run 5 reports an unreachable ring after simp closed both goals. Runs 1–4 were failed attempts. The older run is useful for the individual formulas and carries no claim about retained_step.

The earlier Receipts.json gives the original shared capture paths and SHA-256 digests. I matched source bytes and rehashed all parts against each receipt. In particular the saved Hidden30-5.source.txt matches fec6f82f51697335fd0b6740ba0ad6ed3833af40e2032b0b1685ad13ce2571fb exactly. These are compiler checks, not independent graph audits.





## Part VII arithmetic extension

The files here use the original verified Composite30 and Transfer30 capture paths. The names below are indexed in AllDeclarations.tsv. This section supersedes the narrower coverage in the initial pass above.

* **95.1, SquareWeight.tex:25–54.** OrbExact30.reps_exact identifies all integer pairs in the principal representation count. window_exact uses the two strict endpoints, factors proves every prime divisor of a composite in this window is less than X, and close_identity gives the exact all-integer remainder using the principal discount on primes. For X>23 only the primes above 23 enter. Identification with a(p) there is the field input. change_identity and exact_drift use the actual √X/n weights, log n, the prime square test, the sample X=k^s and arbitrary J and Δ. The resulting error is E+|1−τ|F from independent full and square errors. This proves the algebraic implication at every m. The integral estimates, the input errors and the exponent equivalences still require analysis.
* **98.1, Composite.tex:139–168.** OrbExact30.correction applies to any real test Φ using the same strict upper cutoff RX throughout, with n=1 omitted as zero. The arithmetic λ uses the exponent at minFac on prime powers. Forms states the two local representation-count formulas at p and p². prime_local and square_local prove the coefficient identities separately across all four rows, including the exceptional row. prime_window and character_sum reindex the correction over actual primes with p²<RX, using χ(p) from the Legendre symbol modulo 23 under the stated row-character agreement. higher identifies exactly the powers with exponent at least three. bound_powers proves a uniform bound for this term using a summable envelope independent of R and X under |Φ|≤M and 0≤δ≤1. Still needed are the field classification and the two remaining uniform estimates for the character and all-integer terms.
* **99.1, Composite.tex:186.** OrbComposite30.support proves both support bounds from 0<ε, 0<R<2, p,k,X≥2 and k<R min(X/p,Uε(p)), with the exact fractional powers of 1+log. eventual proves RUε(p)<p for all sufficiently large p. large_product makes k<p uniform for all sufficiently large products pk. OrbExact30.all_cofactors verifies that the explicit double sum cofactorSum loses no primes through its outer cutoff. Neither the cofactor replacement cost nor the evaluation of the logarithmic term follows just from these support lemmas.
* **100.2, Composite.tex:372–385.** OrbCharacter30.actual_kappa_sign needs only 0<δ<1 and cos δ=δ. It uses Mathlib riemannZeta at 1/2, the ordered Legendre series L and the normalized folded theta integral centralC. actual_log_term gives both the bounded residual and positive growth D>log X/4−2E from X>1, |C|≤E and |C+D+κ log X|≤E. In the paper these are boundedness of the reading and the conclusion of 99.1. OrbExact30.positive_main takes eventual boundedness and the eventual cofactor residual for these concrete sums. It proves the residual with error A+B, strict positivity of the leading coefficient and convergence of the double sum to +∞. This step does not supply 99.1.
* **Sign details.** OrbCharacter30.table checks all residue classes by kernel reduction. ordered proves convergence in natural order by Abel summation and upper_L bounds the limit. OrbTheta30.kernel_pos uses integer bounds for both forms and a geometric series over ℤ². kernel_integrable and folded_pos justify strict positivity of the integral. OrbCenter30.actual_zeta_neg proves negativity of the real part of Mathlib ζ(1/2) via its completed Mellin integral, symmetry and ζ(2). The alternate eta presentation kappa_sign is separate. No eta identification is needed by actual_kappa_sign. The coefficient uses the paper's substitutions D_A=ζL and D_C given by the doubled half-line integral. Identification with separately defined analytic continuations, including Poisson folding for D_C, is outside this check.
* **105.** OrbParity30.degree proves the approximation obstruction for every real p>0 and real polynomial with error strictly below one at every integer trace in the Hasse interval, scaled by √p. It counts 2⌊2√p⌋ distinct real roots by sign changes. The field and elliptic trace identifications remain as in the initial ledger.


The expanded records Verified.json and AllDeclarations.tsv add 67 named checks in Arithmetic30.lean (Arithmetic30-5.log) to the original 49, for 116 in total. Validate.ps1 checks all six sources, original private import paths, receipt parts, exits, and one standard axiom report per theorem. Earlier Arithmetic30 logs are superseded. Run 3 had a clean exit with tactic formatting warnings and its matching source is retained. This is shared compiler evidence, without a separate dependency graph audit.

