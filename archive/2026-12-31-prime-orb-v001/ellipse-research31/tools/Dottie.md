# The Dottie folds force oscillation in the two-ellipse recurrence

**Written result with bounded-error numerical inputs.** Use the two actual rows and the test of [Long](../../ellipse30/Long.md). For a fixed nonnegative probability density ρ smooth and compactly supported in (0,c), put W(x)=ρ(−log x)/x and Ŵ(s)=∫ W(x)x^(s−1) dx. Write

    T(Z) = ∑ (Λ₀(n)−Λ₁(n)) W(n/Z) − Z.

There is a simple zero s⋆=1/2+it⋆ of F₁, with 5.100<t⋆<5.125 and F₀(s⋆)≠0. At this point the Mellin transform of T over Z≥1 has residue **+Ŵ(s⋆)**. In particular

    limsup T(Z)/√Z ≥ |Ŵ(s⋆)|,      liminf T(Z)/√Z ≤ −|Ŵ(s⋆)|.

For c<π/5.125 the amplitude lower bound is at least cos(5.125c/2). The same two inequalities hold for the [stationary](../long/Stationary.md) and [word](../long/Words.md) evaluations with the main term subtracted, assuming their stated approximation at this fixed W. For every **fixed** cutoff z≥23 they also hold for the coupled [block logarithm](../fold/Fold31.lean) after subtracting its own pole at 1, described below. The pole survives at every z. A limsup for a moving z does not follow by interchanging limits.

This is an obstruction to improving the square-root exponent in absolute size, and supplies both signs at unbounded scales. It gives no pointwise upper bound, no spacing bound for negative readings, and no assertion for a density varying with Z.

The separate [positive average](DottieAverage.md) supplies a one-sided test on every interval [X,X^(8/3)] without any hypothesis at high zeros.

## Which Dottie theorem

The arithmetic source is [the discriminant-23 reading](../../../work/grand-rh-publish/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23DottieReading.lean#L200). In the strip 0<Re s<1 and |Im s|≤7/6 its full character fold has real part at least 1/96 and the [pole-cleared base](../../../work/grand-rh-publish/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23DottieReading.lean#L221) has real part at most −3/13. The [character bracket](../../../work/grand-rh-publish/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CharacterBracket.lean) supplies a zero between 5 and 11/2. This alone does not exclude a simultaneous mass zero or prove simplicity. The independent test below checks both and narrows the interval.

Here is the normalization from the forms themselves. Let α=2π/√23, Aₙ,Bₙ the full representation counts of the two forms, Uₙ=Aₙ+2Bₙ, Vₙ=Aₙ−Bₙ. Then F₀,F₁ have coefficients Uₙ/2,Vₙ/2. Write G(s)=2α^(−s)Γ(s). Poisson summation on either form sends its full theta Θ(y) to Θ(1/y)/y, since the adjugate binary form is integrally equivalent by a quarter turn. Mellin integration split at 1 gives

    G(s)F₀(s) = ∫₁^∞ ∑ Uₙ exp(−αny) (y^(s−1)+y^(−s)) dy − 3/[s(1−s)],
    G(s)F₁(s) = ∫₁^∞ ∑ Vₙ exp(−αny) (y^(s−1)+y^(−s)) dy.

Indeed the missing origins contribute three in the first row and zero in the second. These are the full folds. The half-fold convention in the [first-disk formula](../../../work/grand-rh-publish/validation/dottie-score/dedekind-mixed-theta/discriminant23-dottie.md) divides each by two, hence the full sextic product is eight times that formula. There is **no** substitution s↦2s here.

A different theorem [SuperZeta.UnitSpectrum](../../../L37/revision-work/lean-ideal73/SuperZeta/UnitSpectrum.lean#L30) concerns the product over squared cosine roots and a corrected spectral sum equal to 2π^(−2s)(2^(2s)−1)ζ(2s). The [pair-spectrum bridge](../../dottie-geometry/PairSpectrum.lean) uses simplicity of a cosine determinant root to show nonvanishing second derivative at a critical height. Neither statement identifies F₁ or its zeros. The [painted fixed-point theorem](../../../L37/revision-work/verification/liu-cylinder/research/hankel/PaintCubic.lean#L62) is injectivity on fixed frames given equal readings. No such fixed-frame hypotheses occur in the word recurrence. The [two-moment disk criterion](../../alpoge-local-437/price23/Dottie.md) is another route with separate disk hypotheses. Here the direct use of Dottie is the arithmetic strip and character fold.

## Error bounds for the height test

[Dottie.py](Dottie.py) and [its output](Dottie.json) evaluate the two displayed integrals on the critical line, with y=eᵘ. Write M(t),C(t) for the completed mass and character respectively. The weight becomes 2e^(u/2)cos(tu), and C′(t) uses −2ue^(u/2)sin(tu). The mass pole is −3/(t²+1/4). The script uses 8192 composite midpoints on [0,3], n≤32 and t=5+j/400, 0≤j≤80.

| Reading | Computed bound on grid | Conservative conclusion |
|---|---:|---:|
| maximum M | −0.0018782791 | M<−0.0018 throughout [5,5.2] |
| maximum C′ | −0.0033768596 | C′<−0.0031 throughout [5,5.2] |
| C(5.100) | +0.0000726268 | positive |
| C(5.125) | −0.0000414342 | negative |

The following estimates bound all errors needed for the table.

* Both forms dominate (x²+y²)/2, so the enumeration through n=32 is complete. The bound Uₙ≤6n for these n follows by the finite check in the script. For every larger n the crude box count gives Uₙ≤45n. Also |Vₙ|≤Uₙ. For 0≤u≤3 the discarded remainder including a possible u factor is at most 3·2·5·3·45 ∑_{n≥33} n exp(−1.3n)<10⁻¹⁰ in the integral. For u≥3 put v=u−3. Since αeᵘ≥26(1+v), the n sum is bounded by 90 exp(−26−26v). Integrate against 10(3+v)exp(v/2) to get less than 10⁻⁹.
* Set x=αneᵘ. The modulus of the second u derivative of exp((1/2+it)u−x) is at most ((x+6)²+x)exp(u/2−x). Bound (x+7)²exp(−x/2) by 49 and exp(u/2−x/2) by exp(−0.65n)≤0.53ⁿ using monotonicity in u. Including the factor 2 and coefficients gives at most 2·6·49·0.53/(1−0.53)²<1500. For the derivative reading multiply the majorant by 5, covering u times the second derivative and twice the first. Composite midpoint errors are bounded by 27·1500/(24·8192²)<0.000026 and five times this respectively.
* To interpolate M and C′ in t use linear interpolation error bounded by sup |f″|/(8·400²). For the truncated sums, ∑6n exp(−αneᵘ)≤12 exp(−1.3−1.3u), by the geometric sum and eᵘ≥1+u. Thus the second and third t derivatives of the integral are bounded by 24 exp(−1.3) j!/0.8^(j+1), j=2,3. Adding the elementary mass pole term gives bounds 30 and 100 respectively. Apply interpolation to the truncated integrals before adding the tail. This costs <0.000024 for M and <0.000079 for C′.
* The computation uses 60 significant decimal digits with correctly rounded elementary exponential and square root. The stated π differs by <10⁻⁴⁹, checkable by 4 arctan(1/5)−arctan(1/239)=π/4 and 40 alternating terms. The resulting absolute error in q=exp(−αeᵘ) is <10⁻⁴⁵. The sine and cosine recurrences start at argument ≤1/4, so the first omitted term is at most (1/4)^46/46! for cosine and smaller for sine. Six doublings multiply absolute complex errors by at most 3 each. Each of the 80 angle additions is multiplication by a unit complex number up to rounding and this initial error. More explicitly, an initial complex error <10⁻⁵⁰ becomes <10⁻⁴⁶ after doubling, and the error after j rotations is ≤(2j+1)10⁻⁴⁶ by the triangle inequality. Horner evaluation costs <10⁻³⁹ in absolute error since |q|<0.28, coefficients ≤192 and the polynomial derivative on [0,0.28] is bounded by 192/(1−0.28)². Even summing 8192 absolute errors of 10⁻³⁵ in each reading leaves <10⁻³⁰. These bounds use the documented arithmetic model of the script, not formal interval replay.

Thus there is exactly one crossing in [5,5.2]. Since dC/dt=i(GF₁)′ on the line and G is nonvanishing there, F₁ has a simple zero. M excludes a compensating pole in the opposite logarithmic derivative.

## Why both signs are forced

For Re s>1, the Mellin transform ∫₁^∞ T(Z) Z^(−s−1)dZ equals

    L(s) = Ŵ(s)(−F₀′/F₀ + F₁′/F₁) − 1/(s−1).

The support of W justifies the lower limit 1. The residue of −F₀′/F₀ at 1 is +1 and Ŵ(1)=1, so the apparent real pole cancels. The Dottie strip and absolute Euler region make L analytic near each real s≥1/2. At s⋆ the residue is +Ŵ(s⋆). Rotating the defining integral for Ŵ(s⋆) by exp(it⋆c/2) gives the cosine lower bound since its density is ρ(u)exp(u/2).

Suppose T(Z)≤a√Z eventually, and integrate the nonnegative tail a√Z−T(Z) starting at some fixed Y. Its transform is aY^(1/2−s)/(s−1/2)−L(s) plus an entire correction. It converges for every real σ>1/2. Indeed a larger finite abscissa would be a real singularity by positivity. To see this, expand the transform at a real point just to the right of such an abscissa, within a disk of continuation across it. Moving left, every Taylor term is an integral of a nonnegative multiple of (log Z)^j. Monotone convergence extends the integral past the abscissa, a contradiction. Now the absolute transform at σ+it⋆ is at most its real value at σ. Multiply by σ−1/2 and let σ decrease to 1/2 to obtain |Ŵ(s⋆)|≤a. Apply the same argument to −T. This proves the claim even without assuming an upper estimate for the discrepancy.

## Exact survival through Fold31

Fix z≥23. Write Pᵢₚ(u)=1−aᵢ(p)u+ξₚu² with ξₚ=a₀(p)−1, u=p^(−s). The series for [Fold31.block](../fold/Fold31.lean#L190) is

    Bᵢ(s)=1+Fᵢ(s)² Gᵢ(s)−2 Fᵢ(s) Hᵢ(s),
    Gᵢ = ∏_{p≤z} Pᵢₚ(u)² · ∏_{p>z} Pᵢₚ(u)Pᵢₚ(−u),
    Hᵢ = ∏_{p≤z} Pᵢₚ(u) · ∏_{p>z} (1+ξₚu²).

Indeed the three singleton weights 1, −1, 0 give 1, Fᵢ²Gᵢ and FᵢHᵢ respectively after convolution with aᵢ. In particular the first 1 is essential even though the full unit coefficient vanishes. The [block logarithm](../fold/Fold31.lean#L204) has transform

    Bᵢ(−Fᵢ′/Fᵢ)=−Fᵢ′/Fᵢ − FᵢFᵢ′ Gᵢ + 2Fᵢ′ Hᵢ.                 (1)

Absolute convergence alone stops at Re s>1/2. The boundary requires another step. Let L(s)=F₀(s)/ζ(s) in this section and let a subscript >z remove all Euler factors through z. Then exactly

    ∏_{p>z} (1+ξₚu²)         = L_{>z}(2s) / ζ_{>z}(4s),
    ∏_{p>z} P₀ₚ(u)P₀ₚ(−u)   = ζ_{>z}(2s)^(−2),
    ∏_{p>z} P₁ₚ(u)P₁ₚ(−u)   = L_{>z}(2s) / [ζ_{>z}(2s) F₁,{>z}(2s)].

For the last equality put v=u². At principal split primes both sides are (1−v)². At turn primes both are 1+v+v². At inert primes the right side is (1−v)(1−v²)/(1+v)=(1−v)². The exceptional prime 23 is among the removed factors. These identities explain which doubled input arises in the arithmetic fold.

For completeness, F₀, F₁ and ζ have no zero at 1+iτ for τ≠0. Use the auxiliary product F₀F₁². Its logarithm on Re s>1 has nonnegative real Dirichlet coefficients by the local tables. At the r-th power the numerator of the local log coefficient before division by r is 6 at principal split primes, 6 or 0 according as 3 divides r or not at turns, 6 or 0 according as 2 divides r or not at inert primes, and 3 at 23. The product has a simple pole at 1 by the Dottie bound on F₁ and the mass pole. For this product f, the inequality 3+4cos θ+cos(2θ)≥0 gives |f(σ)|³ |f(σ+iτ)|⁴ |f(σ+2iτ)|≥1. A zero at 1+iτ would force the left side to zero as σ decreases to 1. The same proof works for ζ. At the real point 1, the quotient L is regular and the reciprocal zeta factors vanish. The removed polynomials have no root for |u|<1. Hence Gᵢ,Hᵢ extend regularly near the entire boundary Re s=1/2.

At s⋆ the additional terms on the right of (1) are regular for both rows. The same coupled residue +Ŵ(s⋆) therefore survives **exactly**, irrespective of z. At real s≥1/2 the only possible pole in the coupled expression is at 1. If

    Ŵ(s) [B₀(−F₀′/F₀) − B₁(−F₁′/F₁)] = ∑_{j=1}^3 cⱼ/(s−1)^j + regular,

subtract Z(c₁+c₂ log Z+c₃(log Z)²/2) from the coupled smoothed block logarithm. This is the correct main term because the transform runs from 1 to infinity. In particular c₃=(Res₁ F₀)² G₀(1). Applying the positivity argument above to the residual proves both signs for each fixed z. For the **unweighted** block, the multiplier Bᵢ alone has no pole at s⋆, so the conclusion specifically concerns the logarithmic convolution.

## A finite recurrence with a fixed artificial zero

Now use the coefficients of [Words](../long/Words.md). To avoid a clash with the block above write Pᵢ(s)=∑_{n<2H} bᵢ(n)n^(−s), D(s)=1−5^(1−s), Eᵢ=DFᵢ. At every fixed compact set in the s-plane and every desired fixed A, increasing the constant in H=C⌈log₂ Z⌉^(2q) gives

    Pᵢ(s) = Eᵢ(s)+O_A(Z^(−A))

also for any fixed number of derivatives. Here take the fixed Gevrey switch of order q>1 from [Polylog](../long/Polylog.md). A direct proof integrates χ̂(w)H^w Eᵢ(s+w) on an absolute line. The switch transform has just a pole of residue 1 at 0 because χ is constant 1 to the left of its transition. Shift to Re(s+w)=−B with B=⌈log₂ Z⌉. Integration by parts in log coordinates expresses χ̂(w) as the compact transform of the derivative divided by −w. Repeating to order 2B+10 costs exp(2qB log B+O(B)) divided by |w|^(2B+10), the compact support costing exp(O(B)). The degree-two bound of [Finite](../long/Finite.md) costs exp(O(B))(1+|s+w|)^(2B+4), including D. On the shifted line |w| is comparable to B+|Im w|, making the integral O(H^(−B+O(1)) exp(2qB log B+O(B))). Horizontal joins vanish by the same fixed-strip bounds. The only residue is Eᵢ(s). Enlarge the compact set slightly and apply Cauchy for derivatives.

The model E₀ is nonzero at 1 because D has a simple zero there and F₀ a simple pole. E₁ has a simple zero at 1. Pin this artificial zero in the cropped polynomial by replacing

    P₁(s) with P̃₁(s)=P₁(s)−2P₁(1)·2^(−s).

This changes only the n=2 coefficient, preserving the unit. For the Dirichlet norm ∑ |a(n)|/n⁴, the original nonunit mass is <1/2 by [Words](../long/Words.md). The perturbation costs O_A(Z^(−A)), so both inverses have bounded norm by a geometric series. Their difference has norm O_A(Z^(−A)) by the resolvent identity. The logarithm-weighted input has bounded norm as well by the divisor bound. Thus the output error through Z is O_A(Z^(4−A)) for fixed W, which is arbitrarily small upon increasing A. This numerical alteration is not needed for the unmodified word identity.

On 1/2≤Re s≤4, |Im s|≤7/6, the Dottie bounds and the Euler region imply E₀ and E₁/(s−1) are bounded away from zero. No other D zero lies here since the next height is 2π/log 5. Dividing the analytic perturbation vanishing at 1 by s−1 preserves its compact error by Cauchy. Consequently P₀ and P̃₁/(s−1) are uniformly separated from zero there for large Z. The finite coupled logarithmic derivative

    −P₀′/P₀ + P̃₁′/P̃₁ − 1/(s−1)

is uniformly bounded on this rectangle, including the removable point. In the Mellin inversion on Re s=4, deform only the central segment across the rectangle. The pole contributes Z, and the new central vertical segment costs O(√Z). The two horizontal joins at ±7/6 and the old vertical rays are still present. Dropping the joins would invalidate the estimate.

In contrast, fix a small closed disk about s⋆ excluding all other zeros of E₁ and zeros of E₀. D(s⋆)≠0. By Rouché, P₁ and P̃₁ each have one simple zero there, at distance O_A(Z^(−A)) from s⋆ by local simplicity. P₀ has none. In particular at s⋆ each signed denominator has size O_A(Z^(−A)) while its derivative stays bounded away from zero. A uniform reciprocal bound through the critical line therefore fails for the actual recurrence. The coupled residues of these finite poles equal +1 before multiplication by Ŵ. This is consistent with the oscillation already proved for the true transform and does not identify a finite-polynomial zero as an exact field zero.

## Evidence

The local prior query for Dottie returned several unrelated declarations. The engine lists the discriminant-23 bounds as source records 2465829 and 2465831. This review uses their source statements and the separate numerical calculation above. The loaded cosine-product discovery 2556848 led to the distinct bridge PairSpectrum.no_flat_fold → Quartet.determinant_root_simple. The frozen audit of caller 3388732 reached 28,301 nodes with zero missing and flagged graph back edges. The direct dependency supplies simple determinant roots under its root equation, giving no arithmetic estimate. This was a source and numerical check without a new Lean build or independent replay.

