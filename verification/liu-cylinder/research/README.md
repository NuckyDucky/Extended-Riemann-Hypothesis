# The middle quaternion and fresh readings

The page numbers below refer to Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, version 2. They identify the comparison. These proofs use project sources and Mathlib.

The [pages 1–100 proofs](../early/README.md) share the same corner map. The finite volume comparison there is equivalent to a signed crossing bound in the supplied network. The size of those crossings remains an input.

[A full turn on the prime cylinder](hankel/FullTurn.md) gives two integer ellipse counts at each level. Their signed difference rotates, while their common rise identifies the flat traces. The corrected first ellipse recovers the identity coefficient at every prime power. The last section measures the exact order of the quaternion paint with any number of independent prime multipliers.

[Recovering crossings and measuring area](hankel/QuaternionPaths.md) gives the total signed weight at interior prime powers from two samples chosen in advance. It also gives a four-sample rule for subintervals, identifies a single powered mark from three samples and measures the turns between successive positions. The cubic term distinguishes the two orientations of a crossing loop. A height coordinate recovers every visit in order.

[Counting all grids](hankel/HelixCensus.md) gives one ordinary zeta factor per prime direction. The [20 negative grids](hankel/HelixColorPi.md) at height 108 connect the three colors to the earlier Stirling normalization.

The [Green progression and persistent deficits](hankel/XiGreen.md) compare the signed tent and the earlier Green scores on one integer grid. The test now counts only centers where a high deficit persists throughout a neighborhood.

The [one-sided dyadic test](hankel/XiWindow.md) combines Lin Xi’s window argument with the cylinder tent and the finite-prime criterion. A cofinal weighted bound on degree-one prime deficits suffices for every fresh matrix. The arithmetic bound remains open.

The [prime-list calculations](prime-lists/README.md) apply the three readings to the splitting field of the cubic of discriminant −23. The [common cutoff](hankel/CommonCutoff.md) compares the finite polynomial test with Newton moments and recovery area on a fixed field.

The [Abel window](abel/SBP-Field.md) uses ordinary primes between one quarter of an integer square and the square. The [comparison with Gaussian windows](abel/SBP-Windows.md) gives the signed weights for the discriminant −23 example and records the estimate still needed. The [signed block test](abel/SBP-Blocks.md) allows cancellation over a whole block of those windows. The [starting indices can be cubes](abel/SBP-Cubes.md) while the cutoffs within each block stay square. A separate [two-sided interpolation](abel/SBP-Powers.md) permits testing individual cutoffs at cubes or fourth powers.

## What inserting a corner measures

Write T and R for the existing turn and reverse turn in [CylinderCornerInteraction](../../cylinder-painting-research/CylinderCornerInteraction.lean). The product in either order is 36. [LiuBetween](LiuBetween.lean) proves that TqR = RqT precisely when the imaginary coordinates of the integral quaternion q are (a, a, −a). All the combined interaction marks satisfy this condition. The three original corners give the following table.

| q | TqR | RqT |
| --- | --- | --- |
| A = i − j | 36C | 36B |
| B = j + k | 36A | 36C |
| C = −i − k | 36B | 36A |

For the ordered pairs (−2, 2), (0, 0), (2, −2), the direct i-coordinate is −12, 0, 12. The k-coordinate with A inserted is 144, 0, −144. The factor −12 is exact. Both readings require the signed contributions. Neither supplies an extra prime measurement.

## The finite tests on pp. 127–144

[LiuAllocation](LiuAllocation.lean) enumerates 3,888 vectors. Each column separately keeps nine. The intersection keeps three. The two columns already have nonzero determinant. [LiuThirty](LiuThirty.lean) places the old slots 8 and 9 at slots 10 and 11, counting from one. The larger test has 13 surviving prefixes at length 16, including all three old pairs. At length 17 one prefix survives and the pair is (0, 0). Length 20 still has one prefix. Passing a prefix test does not assert existence of a completion.

Run `python3 liu_thirty.py` here to reconstruct the 30 rows by rational interval arithmetic and compare them with the Lean input. The ordinates, radii, residual intervals and tail allowances are supplied inputs. The finite tests do not prove that the analytic quantities lie in those intervals.

## What the other readings recover

- [LiuCylinderReturn](LiuCylinderReturn.lean) proves fixed-coset membership is unchanged between g and its square after the same power and conjugation whenever g⁵ = 1 (pp. 100–104). Its modulo-five Möbius identity inverts coefficients of the form χ(k)b. Using the two slots as labels does not identify the groups A₅ and S₃.
- For the degree-24 reading P and the sextic reading s, set A = P − s and H = P − 4s (pp. 177–180). Then 3P = 4A − H and 3s = A − H. The even terms of H vanish when r² = 1. These are coefficient identities. A global field quotient requires the corresponding field and Artin identifications.
- [LiuFreshReadings](LiuFreshReadings.lean) distinguishes the two lists that agree under the old sheet reading. [LiuOriginalProbe](LiuOriginalProbe.lean) identifies the mixed coefficient with a finite sum of products and exactly recovers the original discrepancy on the same prime set. Its `ProbeTest` is equivalent to both `LiuPrime.Test` and `PairTest` with the original mesh quantifiers. These equivalences leave the estimate as a hypothesis.
- [LiuDeficit](LiuDeficit.lean) proves the normalized integer constraints on p. 173, sum −1 and squared sum 1, characterize one missing coordinate. A mixed reading using the resulting mask extracts the corresponding entry of any real list.
- [LiuParseval](LiuParseval.lean) starts with the two uncentered moments. [LiuFourierDeficit](LiuFourierDeficit.lean) starts with the cyclic character sums. For integer multiplicities of total mq − 1, the following three conditions are equivalent. Every nonzero frequency has modulus at most one. Their squared moduli sum to at most m − 1. Precisely one multiplicity equals q − 1 and all others equal q. When m > 1, the first complex coefficient is −χ(−k) in the negative-exponent convention. It identifies the same k extracted by `crossRead`. This last statement uses the phase of the coefficient.
- [LiuSignedBlocks](LiuSignedBlocks.lean) gives the negative part of H for units r modulo 12. It is 8 exactly when r differs from 1, the power k is coprime to 6 and the permutation is a three-cycle. It is zero otherwise. A nonunit example at k = 2 shows why the hypothesis matters. Reversing the coefficient sign in a logarithmic expansion changes which events are negative. For nonnegative weights, grouping reduces or preserves the negative mass. The same windows work before and after grouping assuming (67) for the original mass.

### The last five slots on p. 138

[LiuFinalSlots](LiuFinalSlots.lean) fixes the first 25 entries and checks all 108 allowed endings. The last two entries are free on this finite list. Four of the 18 triples fail, leaving 14 × 6 = 84 full vectors.

[LiuTailCorners](LiuTailCorners.lean) uses [the same triplet paint](../early/LiuTriplet.lean) for the entries a, b, c at positions 26–28. Write s = a + b + c, q = aA + bB + cC and Δ = (TqR − RqT)ₖ. Lean proves

    Δ = 36(b + c − 2a)
    144s + 108 − Δ = 108(2a + b + c + 1).

The acceptance test is |144s + 108 − Δ| ≤ 432. On this alphabet it accepts s in {−3, −1, 1} and also s = 3 when Δ is positive. Neither s nor q alone suffices. The two explicit collisions are in `separate_collisions`. All these calculations read a proposed assignment.

### How much the signed combination adds

Let A and B denote the two Gaussian columns in this paragraph. For nonnegative integers p and q, the combined column pA − qB has remaining allowance

    ∑ eᵢ (|p Aᵢ − q Bᵢ| + p radius(Aᵢ) + q radius(Bᵢ)).

[LiuJointAllocation](LiuJointAllocation.lean) proves the necessity of this bound for every legal full assignment, including accumulated rounding radii. At length 15, A − 8B keeps five prefixes. Their pairs are (−2, 0) and (0, 0). The earlier zero sum excludes the former. At length 16, 7A − 57B selects just one of the 13 prefixes without the old condition. Exactly eight of the 13 pass the earlier compatibility test. The two explicit witnesses establish finite attainability of the zero pair.

[LiuFullCounts](LiuFullCounts.lean) extends the scans to 30 entries. The two-column scan returns 600 distinct vectors. The five-column scan on p. 138 returns 84, all among those 600. Its three additional tests eliminate 516 vectors. [LiuFiveComplete](LiuFiveComplete.lean) proves equivalence with the unpruned five-column terminal test and uniqueness of the 25-entry prefix. Every signed combination above preserves all 600 final vectors. The advantage is earlier pruning. The Python [independent check](liu_table_audit.py) reconstructs all five columns, checks the five starting residuals, and checks the remaining suffixes directly.

[LiuBetweenFibers](LiuBetweenFibers.lean) handles any integral middle quaternion. Zero loses both weights. A nonzero quaternion on the indicated axis retains exactly their sum. Any other quaternion retains both weights. Either highlighted signed component by itself retains exactly the difference.

### Five-cycle orientation and counts

[LiuOrientation](LiuOrientation.lean) defines the positive five-cycle by translation by one on ℤ/5ℤ and proves the two conjugacy classes in A₅. For every permutation of the five roots the orientation of its kth power is χ(k) times its orientation, where χ on residues 0 through 4 is (0, 1, −1, −1, 1). This proves the power law used in the Möbius inversion. Starting the orbit at any root gives the same Vandermonde sign. Decoding assumes ordered reference determinant D with D ≠ −D. Identifying a particular prime's arithmetic Frobenius still needs data.

[LiuCounts](LiuCounts.lean) uses the project's unshifted finite-strip count through height 8/5. Given the local identity for orders of K, ℚ, W and N and the sign, continuity and reflection data for the brackets, it proves

    C_K ≤ C_ℚ + 28   ↔   (C_W, C_N) = (16, 12)
    C_K ≤ 28         ↔   C_ℚ = 0 and (C_W, C_N) = (16, 12).

Equality in the lower counts exhausts the strip for W and N with simple zeros. The proposed degree-12 field, its local order identity, the actual signs and the upper count require independent certification. [LiuContinuations](LiuContinuations.lean) separates ownership of a simple zero from nonnegativity of its two possible orders. Given the reported continuation data, four of 36 tails on p. 163 and at most 16 of 171 on p. 172 have only nonnegative orders. With 59 predecessor prefixes, 112 or more permit a negative order in the last slot. These counts refer to candidates.

### Interpolation and rounding

[LiuMomentCells](LiuMomentCells.lean) verifies the local quartic correction and the translation and tail identities. It gives distinct nonnegative arrays with equal first four moments and a difference of 24 at degree four. The correction has an error bound even though exact reconstruction from four moments fails in general.

[LiuMomentInterpolation](LiuMomentInterpolation.lean) and [LiuMomentCorrection](LiuMomentCorrection.lean) bound a separate Chebyshev interpolation of the exponential. On the archived raw Dottie prefix, twelve moments give error below 7.51 × 10⁻¹³ for offsets of norm at most 67/2048. The fourteen-moment local bound below 1.48 × 10⁻²⁷ assumes a vertical step of norm at most 1/128 and mass at most 50.

[LiuMomentRounding](LiuMomentRounding.lean) includes normalized inputs, integer dot products and final division. For inputs and weights within 2/2⁶⁴ of their exact values, the raw twelve-moment error is below 8.50 × 10⁻¹³. Mathematical floors meet this assumption. On the reflected circle the error bound carries the sum of the absolute completion factors. Certification of any externally computed input table, numerical special-function values and the omitted analytic tail are separate.

[LiuMomentEleven](LiuMomentEleven.lean) uses ten interior nodes and the right endpoint. A weighted mass bound of 190,000 gives error below 9.25 × 10⁻¹² on the disk of radius 1/32, including both circle offsets. With the stated input bounds and integer rounding the raw error is below 9.35 × 10⁻¹². The twelve-moment bound is smaller and holds on a larger disk.

[LiuMomentWeights](LiuMomentWeights.lean) controls the replacement of the nodal interpolant by a degree-35 Taylor polynomial reduced modulo the nodal polynomial. [LiuMomentAccumulation](LiuMomentAccumulation.lean) derives the normalized input bound from component errors of at most one tick of size 2⁻⁹⁶ per summand and a single final rounding. Run `python liu_moment_budget.py` for exact rational examples including signed products, the reflected offsets and an omitted last slot. No archived moment table is asserted to meet the per-summand condition.

### Splitting the two cutoffs

[LiuMomentReuse](LiuMomentReuse.lean) uses 12 reference moments at M = 276,824,064 and 7 full moments at N = 1,442,840,576, for 19 complex inputs in all. Through degree six, subtraction gives the moments of M < n ≤ N. The logarithms in this interval lie between 19.4 and 21.1. On the full disk of radius 67/2048, the outer interpolation error is below 6.223 × 10⁻¹² and the combined error below 6.974 × 10⁻¹². With normalized complex inputs within 2⁻⁴⁷, the integer calculation gives raw error below 9.5 × 10⁻¹². This reduces the number of precise inputs required at the longer cutoff.

[The fixed boxes](../../../lean-ideal73/DottieFixedArcInputs.lean) have normalized component radii of at least 10⁻⁶. Their zeroth interval already permits errors above the target. Removing the symmetric padding leaves one tick per component. The Lean results `core_eleven` and `core_reuse` are conditional on containment in the narrower intervals.

[The arithmetic check](liu_moment_reuse.py) reads the [original moments](../../../archive/2026-11-20-gaussian-circle-phases-v001/moments.json.gz) and [signed blocks](../../../archive/2026-11-21-gaussian-rectangle-v001/signed-blocks.json). It checks the original hash and the common prefix, then intersects the successive rational sum intervals with all 24 recorded endpoints. The eighth block reaches M. All 17 archived reference moments determine unique nearest normalized ticks and the six overlapping reference boxes pass the narrower test at the level of the supplied intervals. This comparison leaves the analytic containment of the archived sums and the precision of the seven full moments open.

## Two other steps in Liu's argument

On p. 103, [LiuOrientationTwo](LiuOrientationTwo.lean) constructs the lift of squaring modulo 4 in the quintic quotient. The substitution is 2X + 3X² + 2X³. Its orbit determinant is 1 modulo 4. The theorem `plus_class` assumes the roots, a reference determinant of +69457 and an even permutation acting by squaring modulo 2. Matching this data to the number field is a separate step.

[LiuOrbitFive](LiuOrbitFive.lean) constructs the orbit in the quotient and exhausts the roots both there and in the residue field. It proves irreducibility over the field of two elements, the integers and the rationals. For either reference sign, `ordered_frobenius` constructs the unique squaring permutation, proves it is even of order five and identifies its class. The theorem `arithmetic_ordering` transfers the conclusion given a reduction map on the ring containing the labeled integral roots and a determinant of ±69457.

On pp. 181–182, [LiuBlocks](LiuBlocks.lean) proves the implication (67) → (66) using disjoint integer intervals. If the liminf of the square sum divided by log R is zero, there are windows with starting points and length ratios tending to infinity where the square sums tend to zero. Applying this to particular negative block masses still requires the liminf hypothesis.

## Two different marking rules

[HigherCircles](HigherCircles.lean) constructs higher fixed circles and independent incoming whole turns. [DottieWinding](DottieWinding.lean) recovers the signed incoming sheets from a single marked step. [DottieDecoder](DottieDecoder.lean) reconstructs the input given the common first landing, parameter, delay and terminal reading, under the stated noncommutation hypotheses. At π/2 two different sign words can collide. [DottieTriplets](DottieTriplets.lean) separates all triples by a mixed initial mark and exhibits four-step collisions for every initial tangent.

[DottieFresh](DottieFresh.lean) adds a mark at every step. Its `run_injective` uses Mathlib's transcendence of π to distinguish finite sign and winding histories at π/2 with exact readings. [DottieTimed](DottieTimed.lean) handles equal lengths on the planar Dottie fixed pair using the stated weight. [DottieOriginal](DottieOriginal.lean) connects the rotor to the original triplet frame and recovers unknown length using a second, calibrated reading. None of these injectivity statements provides an error tolerance for approximate observations.

## Area and prime pairs

[LiuFieldArea](LiuFieldArea.lean) uses planar Lebesgue area of the sublevel sets of the actual mixed-theta reading. For each compact subset of the open right half of the critical strip, `Thin` asks for arbitrarily small positive thresholds with area arbitrarily small relative to the threshold squared. Theorem `field_iff` identifies this condition with the field's Dedekind RH. In the one-scale test `margin_of_area` the area and oscillation estimates must use the same radius and threshold. The test does not assume an iteration-depth image represents these sets.

[LiuAreaSchwarz](LiuAreaSchwarz.lean) uses the next box as a buffer. Let R be its inset and M a positive upper bound there. Such bounds exist by compactness. A zero in the original box forces sublevel area at least π(tR)² at threshold tM for every 0 < t ≤ 1. This is Schwarz's lemma applied at the proposed zero.

[LiuAreaOrder](LiuAreaOrder.lean) proves the local shape and area laws on the same mixed-theta reading. For a zero z of order m the local factorization is F(w) = (w−z)ᵐg(w). Put c = ‖g(z)‖ > 0. In a fixed sufficiently small neighborhood, the low set at level c tᵐ lies between concentric disks of radii a t and b t for each 0 < a < 1 < b and all sufficiently small positive t. For a general threshold ε the area divided by ε^(2/m) tends to π / c^(2/m). The limiting area ratio after halving ε is (1/2)^(2/m), strictly increasing for positive integer m. The field result covers a hypothetical zero anywhere in the open critical strip. These are limiting statements with no assumed numerical resolution.

[LiuCenteredReview](LiuCenteredReview.lean) subtracts the centre in proportion to the prime weights. When the total is nonzero, the squared discrepancy equals the sum of the squares of the individual contributions plus the signed sum over **ordered distinct** primes. In a positive-discrepancy window, `estimate` bounds the individual squares. The remaining pair test, with the original quantifiers and one-sided sign condition, is equivalent to `LiuPrime.Test K`. This leaves the signed pair estimate open.

### Same-input estimates and even coefficients

[LiuAreaScale](LiuAreaScale.lean) tests the real and imaginary parts of the entire mixed-theta reading at the same input. On arbitrarily large right boxes with index n, one dyadic level t = 2^(−k) must give joint area below t²/(n+1). This is `Scale.field_iff_sparse`. [LiuAreaEven](LiuAreaEven.lean) pairs the series about 1/2. For the finite version first fix the box and level, then ask for arbitrarily long sums at threshold 2t. A single sum also suffices if the uniform error is certified below t. [LiuAreaError](LiuAreaError.lean) accounts for the integral of the squared error. [LiuAreaRay](LiuAreaRay.lean) uses the original Super Zeta angle bound on comparison products. The roots of the actual truncated series are unrestricted.

[LiuAreaJet](LiuAreaJet.lean) evaluates a complex reading F with a square-zero coefficient v F′. At a zero s of order k, division of the coefficient by the ordinary reading with v = w−s tends to k as w approaches s through the punctured neighbourhood. In direction u the leading response is a uᵏ, with the same a whose magnitude normalizes the area law.

For the paired polynomial Pₘ at w put u = w−1/2. [LiuAreaCoefficients](LiuAreaCoefficients.lean) gives Qₘ = u Pₘ′ by multiplying the j-th even summand by its original degree 2j. Both Pₘ and its derivative converge locally uniformly on the open right half of the strip.

[LiuAreaSlope](LiuAreaSlope.lean) proves `Scale.field_iff_quadratic`. For each original right box there must be one constant C ≥ 0 such that at **every** w in that box **arbitrarily large** m satisfy

$$
\Re(\overline{B_m}Q_m)+C|B_m|^2\ge0,\qquad B_m=uP_m(w).
$$

The cutoff may depend on the observation point. The inequality makes sense even if one truncation vanishes. When Bₘ is nonzero it says Re(Pₘ′/Pₘ) ≥ −C. If the continuation had a zero of order k at s in the open right half of the strip, then for every tolerance δ > 0 and all sufficiently small positive t, all sufficiently large m at w = s−t would give |−t Re(Pₘ′/Pₘ) − k| < δ. This order of limits is essential. The equivalence leaves the box-wide lower bound for the field coefficients to prove.

See the [Lean 4.37 runner](../../lean437/README.md). The groups are `early`, `middle`, `dottie`, `allocation`, `orientation`, `orientedtwo`, `orbitfive`, `counts`, `endings`, `deficit`, `moments`, `eleven`, `reuse`, `blocks`, `signedblocks`, `fieldarea`, `schwarz`, `multiplicity`, `areascale`, `areajet` and `centered`.

### The two ordered triples

[LiuPaintBlock](LiuPaintBlock.lean) evaluates the original corner products with integer coefficients, so the raw sum equals three times H. In the common order rⁱ and τrⁱ the normalized diagonal blocks are T + (i+j−k)D. The scalar matrix T is the negative Gram matrix of the three marks and the skew matrix D has first row (0,1,−1). Both identities D² = T and DᵀD = −T hold over the integers. [LiuPaintThree](LiuPaintThree.lean) reduces the entries modulo three. D is nonzero and square-zero on balanced triples. On unrestricted triples its cube vanishes and its square can survive.

[LiuPaintRelative](LiuPaintRelative.lean) compares the two character readings χ(g⁻¹h) and χ(gh). Their difference is three times the product of the two signed turns. This product is invariant under simultaneous relabelling. Separate conjugacy classes do not in general supply that common labelling. The adjacent powers of one Frobenius element have a common frame by construction.

[LiuPaintPair](LiuPaintPair.lean) recovers the real and imaginary parts of the complex product $\bar z w$ by contracting the three probes against T and D. [LiuPaintArea](LiuPaintArea.lean) identifies the diagonal reading with 18 times squared magnitude after reversing the sign. [LiuPaintMatched](LiuPaintMatched.lean) evaluates nonnegative triples at $B_m$ and $Q_m+C B_m$. If $M_r=\frac13\sum_i x_i y_{i+r}$, then

$$
M_0-\frac{M_0+M_1+M_2}{3}
=2\big(\Re(\overline{B_m}Q_m)+C|B_m|^2\big).
$$

Thus the comparison in the preceding section is exactly $2M_0\ge M_1+M_2$, with the same box, constant, observation point and truncation lengths. The reference ordering stays fixed. The identity does not establish the sign for the arithmetic coefficients.

### Area of failed comparisons

[LiuPaintDisk](LiuPaintDisk.lean) uses the same two rows with the reference order fixed. Let E(n,C,j) be the set of points of the n-th right box where the alignment comparison fails for truncation j. For each fixed $0<q<1/2$, `field_iff_area_of_misalignment` identifies field RH with

$$
\forall N\in\mathbb N,\quad
\exists n\ge N,\quad\exists C\ge N+1,\quad
\text{for arbitrarily large }j,\quad
\mathrm{area} E(n,C,j)\le \pi(q/C)^2.
$$

Here j is one truncation length for the entire area measurement. At a hypothetical zero s of order m in the open right half of the strip, the real part of the logarithmic derivative differs from $\Re(m/(w-s))$ by a locally bounded term. If M bounds its absolute value, the disk of radius $r=m/(2(C+M))$ centered at $s-r$ forces failures pointwise for all sufficiently long sums. The pointwise cutoff can vary across the disk. Increasing unions give the area conclusion without requiring a uniform cutoff. For any $0<2q<m$, all sufficiently large boxes and thresholds then have area strictly above the displayed limit for all sufficiently long sums. The proof leaves the upper estimate for the actual field coefficients open.

The proof term of `field_iff_aligned` uses T and the real pairing. The skew matrix D, inversion difference and reduction modulo three supply additional identities. The alignment test does not take any of these identities as its arithmetic estimate.

### The exact all-field target

[LiuPaintERH](LiuPaintERH.lean) imports the [original statement](../../formal-target-integration/FormalTargets/ExtendedRiemannHypothesis.lean) unchanged. `statement_iff_fixed_order` equates it to the fixed alignment test for every number field. `statement_iff_area` equates it to the displayed area test for every number field with $q=1/4$, giving $\pi/(16C^2)$. Either estimate for the actual mixed-theta coefficients would complete this route. The estimate remains open. `positive_gap_failure` verifies that the nonnegative probes of $1$ and $-1$ fail the alignment comparison. This tests the inference from entrywise positivity alone. The example makes no claim that a field realizes this pair.

[LiuEntireField](LiuEntireField.lean) constructs the entire continuation of $(s-1)\zeta_K(s)$ and reduces the statement for one field to its open strip. [LiuPrimeRight](LiuPrimeRight.lean) handles $\Re s\ge 1$. At $s=1$ the residue is nonzero. For real $x>1,t$ the prime ideal Euler product and $3+4\Re v+\Re(v^2)=2(1+\Re v)^2$ for $|v|=1$ give

$$
\left|\zeta_K(x)^3\zeta_K(x+it)^4\zeta_K(x+2it)\right|\ge 1.
$$

A zero at $1+it$ for $t\ne 0$ would force the left side to tend to zero as $x$ decreases to one. The fourth power supplies at least four vanishing factors, while the pole costs three. This argument uses the prime ideal Euler product from the [pinned dependency subset](../../lean437/README.md#open-attribution-check). Run `python verification/lean437/check.py painttarget` to check the two equivalences and their dependencies.
