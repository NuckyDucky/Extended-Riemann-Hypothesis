# §§33 and 36 optimization checks

Edition 8c0a563b1111f17ba8d343f4310eec0736c9bdf8. All locations below refer to the edition under ../../orb-integrated30/source. These are component proofs. Propositions 23.1 and 33.1 are checked on actual scales below. The remaining results of §§33 and 36 have component proofs.

## Evidence

First passing version preserved as Joint30-3.txt SHA256 e33c7dcec373e17c39e96f98280e705470f16a36b39641eaa273f1f8b2d7133d. Imports at lines 1–7, all from shared Mathlib. Joint30-3.log exit 0, six reports with propext, Classical.choice and Quot.sound. Lean 4.37.0 via L37/Check-SharedLean.ps1 -Source with absolute path and no ProjectLib. Earlier numbered failures and the draft are historical. No independent replay or graph audit claimed.

## Matches and gaps

* FiniteWindows.tex:21, 33.1 finitebound. Joint30-4.txt:147 Finite30.finitebound proves the discounted sum for any list of positive lengths with a per-piece inequality for translated cumulative excess, including the exact exponential and M b^49. Finite30.optimal at 131 constructs the price-ordered permutation by insertion and proves its bill at most the input bill for every input order. It uses real costs and the printed strictly positive lengths. The actual prime-integral and tail proof is now in Dyadic30 below. Tie handling and the exact binary list follow in the completed Dyadic30 proof. Example 33.2 and the subsequent asymptotic comparison are unverified here.
* FiniteWindows.tex:132, 33.3 envelope. See Trim30 below for the fixed-window problem. The varying-window line arrangement remains outstanding.
* FiniteWindows.tex:207, 33.4 tiny. See Tiny30 for the integer separation and projection estimates. Slab completion and uniform asymptotics remain outstanding.
* JointWindows.tex:28, 36.1 mixtures. Joint30-4.txt:14 Joint30.finite proves the finite orthant alternative by Hahn–Banach, including positivity of weights and division by their positive sum. Joint30.simultaneous at 62 uses finite projections and closed-set compactness for arbitrary index types and all finitely supported tests. Joint30.sparse at 175 gives at most m+n positive coefficients preserving the entire normalized column combination in dimension m+n, assuming a linear functional equal to 1 on all columns. This functional corresponds to the sum of cell coordinates. Joint30.joint at 197 proves both sides with separate errors e₁+e₂+e₃. Inputs are a nonempty compact convex set of grid readings, primal approximation and upper properties, dual approximations controlling every core, per-mixture grid performance and realization with explicit loss. For the finite case the intended parameters are 0, 0, 4b(m+n)W/(g M^100). For the general case they are 2sW/g, 2sW/g, 4bNW/(g M^100). See the later LP and physical construction checks for extensions. A single application to normalized prime readings and the grid error on actual addresses remains outstanding.
* JointWindows.tex:128, 36.2 pointmin. The endpoint distribution, smoothing, collision counting, concentration over simultaneous tests and asymptotic normalization remain outstanding.
* JointWindows.tex:284, 36.3 gridiff. No proof here of the global implication using the main theorem, the adjacent-test construction and uniform trimming.

## Prior inspection

Engine guide and TurnSlack module stats, live437 minimax query, Night.ps1 prior TurnSlack, proof-library and recovery searches, local source and receipt work/tensor-audit29/Smoke/slack-i/TurnSlack.{lean,log}. The latter includes translated excess and window bounds. They do not supply the minimax application above. The lead also provided the prior scout result. This is a bounded search. No absence or novelty inference.

## Additional checked matches

Windows30.lean SHA256 7A282153926029E3CB7622A1AD764091F7EBB499A6B4309845BA529DEA6C26C1. Imports at lines 1–3, shared Mathlib only. Windows30-1.log exit 0, five reports with propext, Classical.choice and Quot.sound through the same checker.

* §33.1, dycalc cell procedure, Windows30.lean:7 Finite30.cell proves existence of a maximizing endpoint or the indicated stationary point in each closed cell, including g=0, by an exponential tangent bound.
* §33.3, Windows30.lean:37 Finite30.envelope selects one maximizing legal lift per cell and proves global finite optimality for arbitrary readings (including cell lengths and weighted sums). At 47 Finite30.vertices reduces any finite positive-denominator affine ratio on a convex combination to the vertex tests.
* §33.4 and §36.2, Windows30.lean:101 Finite30.logGap proves 1/(Z+1) separation of the logarithms of unequal positive integers, with only the first integer bounded by Z. Covers large powers on the second side. The distinctness of prime products and the consequences for the projections still require a separate argument.
* §36.1, Windows30.lean:63 Joint30.gridBudget proves the absolute bound with constant 68 from the printed grid count, s=√(bR)/M^50, s≤Q≤2R, positive b,R,M,g and nonnegative W. It retains the two exact 2sW/g errors and 4bNW/(gM^100) term. The eventual count and scale hypotheses still need to be verified for the physical construction.

## Proposition 23.1, signedeq

SignedInterval.tex:83, both directions at every scale. Signed30.lean SHA256 BBA109C9F9D6A0E5347F8929DE4C17C2977A5A0559BB02658BFFFA82FCFFFFC1. Import TurnFront with ordered project_libs from ../Intervals/Front.json, loaded revision 4761b68fa658b332ce2501dd745bfbacbd68d008f88612575b2816a2f957000b, no separate replay. Signed30-1.log exit 0, six reports with propext, Classical.choice and Quot.sound.

PrimeOrb.Signed30.signedeq at line 88 takes any real threshold A. Substitute log q + 6 * (s.b : ℝ) / s.m for the printed P. The integral normalization is TurnMean.discrepancy with s.core.logLength for the printed A. The point lies in logs s.H. The witness is a closed subinterval with positive length strictly less than the supplied δ. PrimeOrb.TurnMean.signed_dip (TurnMean.lean:335) gives a point of the open interior for every interval satisfying the inequality, as applied in the reverse direction. New local_read at line 17, fixed_read at 36, local_upper at 43 and short_component at 57 use the finite prime support, closed core and actual nonnegative prime weights. The proof handles either endpoint of any component. Prior inspection includes the loaded signed_dip search, Night.ps1 prior signed_dip and TurnMean, TurnIntegral and TurnClass sources.
## §33.1 actual-scale calculation and §36.2 collision

Initial checked Dyadic30-3.txt SHA256 1D4F8EE25F0558B96AB0303D2AF10498E5BE3E69CBC08AD9733B58FBC5A2C95C. TurnFront under the same ordered Front.json import pin as Signed30. Dyadic30-3.log, exit 0 with 14 reports limited to propext, Classical.choice and Quot.sound.

* PrimeOrb.Dyadic30.mass_int, line 53, handles the entire log slab using TurnIntegral.interchange. It does not restrict the window to the admissible dilation family. The mass is the band weight at exp(v−log X) with TurnMean.turn, with the printed S identification via slab_mass on all v≤log b.
* intExcess, line 27, uses the finite prime range and translated indicators. dyadic_piece, line 68, bounds the signed discrepancy after enlarging the domain of its positive part. tail_bound and mass_le_tail at 113 and 136 take the first prime and handle an empty tail. tail_piece at 152 and half_factor at 164 give the alternative remainder estimate and the exact prefactor.
* maximum_D and maximum_W, lines 251 and 268, prove existence of the maxima including the zero convention for an empty prime set. The D maximum assumes a nonempty allowed y interval. Y₀ and Y₁ are expressed as log X ∓ 2 log b.
* finiteU and finite_average, lines 202 and 232, apply to every supplied positive decomposition in arbitrary order whose widths sum to r−l. Valid grants each part any upper bound on the positive-part maximum or width times a certified W. This includes the paper's lengths and values, without needing a bound on the number or placement of parts. The final proof below also handles the floor/binary data and sorting directly on the same type of lists.
* PrimeOrb.Collision30.identify at 305 and isolated at 329 give the ordered-pair argument after differencing and choosing the nonnegative period index. For unequal entries within each pair, q>1, q<p,v, p,v≤Z and 6a<1/(Z²+1), closeness of the log-ratio difference to k log q within 6a forces both pairs equal and k=0. The deduction of initial closeness from a collision and the exceptional-weight summation remain unverified.





## Expanded §36.1 optimization

Joint30-4.txt SHA256 263E6E62F47199F6A80AB038D8A1A35BC7EC124503DB8F9CCF659981A8ADA3D9. Imports lines 1–8, shared Mathlib only. Joint30-4.log exit 0, eleven standard reports, linter notices on redundant tactic sequencing. Same initial six proofs. Joint30.policies at 228 proves common randomization over finitely many pure lift assignments for an arbitrary family of tests with no compactness hypothesis on the test index. Joint30.allocation at 255 combines the dual comparison, compactness, and sparsification into one theorem for finitely many normalized columns on m+n rows under fixed cell constraints. Joint30.twoEnds at 292 proves a 2s loss from agreement on the interior and exclusion outside a consecutive block. Joint30.trim at 329 gives the exact weighted min(h,4bN/M^100) from the per-prime losses. Joint30.trimmed_level at 346 carries those losses to the normalized score with 4b(m+n)W/(gM^100). These lemmas still require the physical projection, cell cuts and per-prime estimates to instantiate the printed construction.


## Proposition 33.1, finitebound, complete list construction and ordering

Current Dyadic30.lean SHA256 E77D0411E9F3AED6F3622A44CD32C4FDDB4010A448CC9E50F6D1F7CF0FC1E789. Dyadic30-4.log, exit 0, 19 standard reports including the original 14. Identical TurnFront pin to Signed30.

PrimeOrb.Dyadic30.printed at 527 works for every regular scale, 0<r−l≤1, −log b≤l, r≤log b and k a natural number. The binary representation is encoded by a duplicate-free list of exponents bounded by k and the sum identity for the floored value. The positive remainder is added only when nonzero. The result uses Paper.turnMass on all of I. For every permutation the claimed factor multiplies the discounted bill, and every ratio-sorted permutation has bill no larger. expansion at 435 proves the exact floor identity and both bounds on the remainder. min_order at 474 handles ties by moving the cheapest element of any competing list to the front. prices at 518 and maximum_W at 268 supply attained Dⱼ and W bounds, with W=0 allowed for an empty list. The theorem allows certified upper bounds as inputs as well. The earlier finitebound and optimal in Joint30 are auxiliary now.

JointWindows.tex:284, §36.3. PrimeOrb.SignedGrid30.negative at 585 takes any finite family of closed subintervals of D, positive lengths and nonnegative weights. A negative weighted average of normalized excesses gives a dip in the open interior of one test. Applying it at B_D requires the upper comparison on actual cores. The eventual forward implication remains unverified.

## Proposition 33.4, quantitative separation

Tiny30.lean SHA256 E67A89AAAC3F271E887E625076F8B1317D7A7FB5AD08357607CB67C94A7EF8D4. Imports lines 1–4, shared Mathlib only. Tiny30-2.log exit 0, four standard reports with a linter notice about tactic sequencing. PrimeOrb.Tiny30.separated at 29 for all integer k bounds projection separation by 1/(Z+1) when p<r≤Z. Its gap argument uses primality and the ordering. projected_disjoint at 81 handles the full extended intervals. tiny_margin at 57 and physical_margin at 69 give the exact 1/(4Z) cutoff and 3/M^100 physical buffer, subject to 12b(Z+1)<M^100, Z≥1 and the lower slab edge on the starting coordinate. The residue completion and PNT estimate are separate.


## §33.3 physical construction and exact trimming

Trim30-3.txt SHA256 CE84F60C7CA5719896DD626001306D1EF2E63878F6605202E1F0B4687577483A, Trim30-3.log, exit 0, 14 standard axiom reports. Import TurnFront with the same pin as Signed30. Earlier Trim30-1.txt preserves the first two proofs.

* PrimeOrb.Trim30.discard at 15 and regular at 52 construct a regular core from a fundamental band on the slab with no lower length bound. They allow the full M^100 count and use the condition 4bN/M^100 ≤ 1/M^3. The previous TurnGeometry.regular required M^95 and charged 8bN/M^100. This proof charges each interval once according to whether it survives the trim.
* lost at 99, core_trim at 127, actual at 154 and all_windows at 172 transfer the exact min(h,4bN/M^100) loss to integrals for every X and window for a single core. The horizontal width bound and the removed logarithmic length bound use the two orders of integration of Peak.swap. score_mono at 207 gives the reverse comparison by inclusion. trimineq at 224 gives the two-sided gap to the supremum over all regular pairs given the untrimmed optimum and count.
* PrimeOrb.Mesh30.cover at 260, make at 280, pair at 380 handle any strictly increasing mesh with cuts 0 to log q. For every legal assignment, produce a fundamental band and regular core with exact band interval count. These extend OrbitPair.make/pair from the historical cylinder comparison to arbitrarily small cells. cell_sum at 411 and attained at 446 give the prime integral as the sum of constant readings times cell lengths, with no hypothesis on endpoint values.

### Exact upper bound and the maximizing mesh

Trim30-6.txt SHA256 F6852AFB0493ED1F2B457418E040297ED7F65B3DA83D641185B2291F0D206890 and Trim30-6.log exit 0 with 21 standard axiom reports and two dif_pos deprecation notices. Same pin as Trim30-3.

* Mesh30.upper at 476 integrates a nonnegative deficit over finitely many periods meeting the slab. A cover suffices because the total length is exactly one period. score_upper at 570 applies this to the actual score. envelope at 617 proves exact attainment on a maximizing mesh and the two-sided gap to the regular supremum with the sharp minimum. Endpoint ties are removed by a finite null set.
* cuts at 689 projects an arbitrary finite jump set modulo Q and orders the cuts. jumps_count at 768 bounds the number of jumps. addr at 780 proves the reading is constant across open cells avoiding jumps. legal_point at 806 and winner at 834 supply a maximizing lift for a single point and for an entire cell respectively.


### §33.3 fixed-window result on actual scales

Trim30.lean SHA256 7572B5CCA5BE51FE9115411D90B75CF45B20B7AC376DCB7D157E5B20209E0F7B. Trim30-9.log exit 0, 24 standard reports and the same two dif_pos deprecation notices. The earlier automatic result is also preserved as Trim30-7.txt with Trim30-7.log, exit 0.

* Mesh30.automatic at 878 supplies the maximum over all integer lifts pointwise, an integrable envelope on the period, a fundamental band inside the slab attaining its integral, and the two-sided regular supremum estimate. The earlier score_upper applies to every competitor by the defining IsGreatest property.
* Mesh30.size at 943 and scale_envelope at 983 remove the count and smallness assumptions on the actual scale. Inputs are 1 < q, −log b ≤ l ≤ r ≤ log b and log q ≤ 2 log b. The selected count n is at most twice the visible prime count plus three. The error uses n itself. The paper uses the looser twice-the-prime-count-through-Z₁ plus four. The source uses a finite set filtered by the exact closed logarithmic bounds and gives a direct integer bound through M³. It does not introduce a separate prime-counting function. The integral uses Ioc with null endpoints.
* The final sentence of §33.3, varying both endpoints and taking the maximum over the complete line arrangement, remains separate. Windows30 proves the ratio comparison under a vertex decomposition.
### §36.1 finite weighted tests to consecutive subintervals

Joint30.lean SHA256 608BE2EDC7B22B3EFFF4DE1FFE6CF15C9D3C2DB8AE15E4118B0511229AFA0F12. Joint30-7.log exit 0, 14 standard reports. Shared Mathlib only, lines 1–9. The same sequencing notices remain in the earlier trim proof. The addition of Tuple.Sort moves earlier Joint30-4 line references by one.

* fractions at 375 takes a nonempty finite choice set per cell, positive normalized lengths of total one and arbitrary real readings for each choice. For every probability vector a possibly different assignment achieves at least B in weighted sum. The result is one positive allocation with the prescribed masses and every test at least B, supported on at most m+n choices.
* division at 425 sorts this allocation by cell and constructs strict consecutive cuts from 0 to Q, with exact widths and containment in the original cells.
* mesh at 504 combines both with the physical widths of the cells. Given the weighted sum hypothesis on one assignment per probability vector, a single refinement of at most m+n pieces and one assigned choice per piece achieve B simultaneously for all the integrated readings. The threshold offset can be included in the cell readings. This proves the finite optimization and interval subdivision with the printed count. An application still needs to identify the common legal choices and weighted envelope on the prime jumps, apply the physical band construction, and transfer the normalized bound to V and B. For arbitrary families the physical grid error and asymptotic estimates remain separate.

The six final source and log pairs have 72 standard reports in total, including imported results. These are shared checker receipts and axiom outputs only.
