# Independent check of the signed twist strip and a larger range of singleton dominance

I reviewed [Strip](../harmonic/Strip.md) and the parts of [Dual](../review/Dual.md) it uses. The claims checked here are written analysis. No Lean replay or claim of a missing declaration is involved. The original inputs are the two exact form counts, their multiplicative table from [Review §2](../../digest31-review/Review.md), periodic discrepancy with any constant, and the directly proved analytic estimates in the linked notes. The additional argument below uses the quantitative prime mean in [Critical, (9)](Critical.md). In particular the proof does not need a general theorem on exceptional Dirichlet zeros.

## Verdict on Strip

The displayed estimates (A), (B), (8), (11)–(15) survive my checks. The gap coefficient 2/3 is the critical feature. It is a bound on the absolute prime **trace of a**, not a claim that an arbitrary twist of a mass or zeta factor is free of exceptional zeros. Several details are important.

1. **Twists, even and imprimitive.** On integers a Dirichlet character extended by zero is completely multiplicative. Thus taking the convolution inverse or the logarithmic derivative commutes with multiplying the coefficients by χ, including at powers of primes dividing c. The local reciprocal polynomial becomes 1 at such primes. Its two roots in the factorized expression have modulus at most one at all primes, with one slot zero at 23. On σ>1 this gives absolute Euler nonvanishing. The continuation to σ>1/2 is obtained from the actual bounded periodic sum, with growth controlled by the modulus c rather than the primitive conductor. This proof applies to an induced character without a separate comparison to its primitive representative.

2. **No exceptional zero assumption.** On the real axis above one the contribution of the powers beyond primes to each logarithmic derivative is O(1), uniformly in χ and t. The coefficient identity 3|a(p)|=2m(p)+a(p) is exact including p=23, with value 3 there. The positive simple pole of M at 1 contributes 2/(3η). A possible zero of F at 1 contributes a nonpositive term to the upper majorant. On the compact remainder of the interval one uses nonvanishing for real σ>1. This proves (1). Integrating an absolute derivative bound also bounds the chosen complex logarithm including its imaginary part when starting on the Euler branch. There is no need for an independently uniform bound on arguments of the twists.

3. **Local zeros and vertical bounds.** On the disk centered at 2+it of radius 11/8 the real part is ≥5/8, so partial summation gives log growth O(log(3c(2+|t|))). Removing all zeros of radius ≤5/4 increases the logarithmic modulus at the center by at least log(11/10) each. The logarithm of the quotient is analytic on the inner disk. The indicated Carathéodory coefficient argument is valid, with 9/8<19/16<5/4. The terms in (3) have nonnegative real part at 1+η+it, and the nearest hypothetical zero would contribute ≥1/(η+1−β). Thus C₁d≤1/12 gives a gap ≥d/(3H). In the shrunken strip every removed zero has horizontal separation ≥4v at 1+it. The distance comparison 3/5 follows by comparing 4v−v with 4v+v on the horizontal axis, and imaginary separation only improves it. Since the sum of inverse squared distances is O(H²), the change in the principal parts across 2v is O(H), not O(H²). This gives both the required logarithmic derivative bound and a bound H^(2/3) for inverse powers of the branch with |λ|≤1. The pointwise bounds on H work uniformly across each rectangle using its maximum H*. The proof includes real exceptional candidates for Fχ. It does not yield a general zero-free result for Dirichlet L-functions or a fixed-width strip.

4. **Smoothing and sharp endpoints.** The kernel T((1+1/T)^(s+1)−1)/(s(s+1)) equals the Mellin cutoff averaged over the multiplicative interval [1,1+1/T] with density T in the base variable. At n=X its averaged weight is one and at n=X(1+1/T) it is zero. The individual ramp integral at ratio 1 vanishes by closing to the right. On the right line the tail starting at T² is O(XL²/T), and the horizontal segments cost O(XH*/T³). On the new line the integral of the kernel up to T² is O(1+log T). The divisor estimate for the de-averaging interval counts each pair by a smaller factor ≤√(2X), with a harmless factor two. Prime-power coefficients individually cost ≤2 log(2X). These bounds justify the sharp sum, including real X at jumps. The same smoothing works for the deformed series since its absolute coefficients are bounded by τ. A fixed bounded-variation kernel costs only its supremum and variation by partial summation on the actual support. At possible discontinuities one can use the finite sequence of sample values directly.

5. **Periodic weights and the modulus.** Factor off the full prime-to-unit obstruction d, allowing primes dividing c to any exponent. Parseval on the unit group gives l¹ cost at most √φ(c) for each d even when d itself is not a unit. The small- and large-d costs in §4 follow from the sums of r^−1 and r^−3/4 over the squarefree divisors r of c. For the prime-power sum the nonunit terms cost ≤2ω(c)log X. The low-modulus logarithms (1+log c)² can be absorbed in the exponential constant, and at c>exp(√L/2) the trivial bound suffices. Thus (A) holds also with the prefactor √c alone after shrinking κ. This applies to every residue table independently at each cutoff.

6. **Transfer from Dual.** Its quarter-turn preserves each integral representation count on the dual side, and the same radial bump gives the same transform at norm n. The Hessian has Smith factors 1,23. The kernel has odd order even at even modulus, so 2Q=0 on it plus homogeneity forces Q=0. If 23 divides v, the image condition has index 23 and 23|Q* is precisely that condition. Expanding Q*(Hy+vz) gives s=n/23 mod v since 23|v. This also handles v divisible by higher powers of 23. Parseval over the inverses of units gives the stated 23v bound including v=1. The local identity a(n)²≤(m*a)(n) is valid at 23 with linear correction. Cauchy on shells then costs O(K(√v+K)) per normalized divisor block. The two summands of (6) of Dual give O(c t^(1/3)) for radius √t≥c, using c√(√t)≤ct^(1/3). In the middle interval √c≤√t≤c the ratio of √(cD_c)√t to c t^(1/3) is ≤c^(−1/6)√D_c. Below √c the trivial t bound suffices. Thus both subtracted endpoints in the large-k part of Strip §5 are legitimate. The small-k part is bounded by √(cXK) times the exponential saving via the mass area bound. Its exponent at k=K still has log(2√(X/k))≥L/4. The choice λ=κ/2 leaves a positive saving. Interpolation with Dual gives (B). There is no conclusion here of √c with a uniform exponential saving for the squarefree sum at all moduli.

7. **The longer finite route.** In [Balanced](../review/Balanced.md), (1_*−a*M)^r vanishes through X inclusively because each nonzero factor has norm strictly above X^(1/r). The first-attainment rule is a single interval once the other coordinates are fixed. The inequality using V≥exp(t−1) must precede extending the nonnegative domain. The growing constants t^(5j/3), binomial sum ≤2^r and bracket (r⁶/L)^(1/3) are consistent. In Strip §7 the induction on b uses the differentiated identity ∂b=−b*Λ_a and the de-logarithm integral. The constant K can be chosen after the large-x threshold since the relative errors tend to zero uniformly for K≥1. The induction for smaller real arguments follows by flooring and eventual monotonicity. I found no need for a new cutoff error in that argument.

8. **Marked populations and small labels.** The marked polynomial is 1−λa(p)x+ε(p)x² because the square term is unmarked. For x=χ(p)p^−s the first-order logarithm of P_p is −a(p)x. Thus the compensator in (10) has precisely the required negative exponent. The factors in the last product are entire as functions of the deformed numerator even at its zeros, with quadratic errors on the working rectangle. The logarithm is taken only of the undeformed, nonvanishing objects. The branch is fixed by horizontal continuation from the Euler sum and is consistent over the rectangle. In the finite Aχ factors one must keep λ on a prime dividing c if it exceeds z and occurs once. Strip does this. The support for d is finite since b vanishes above degree two. Every exact j uses a separate table before projection. There are at most 1+log X/log 2 projections, so the resulting bound is on the sum of absolute signed **cell totals**. It cannot be interpreted as an estimate on Σ|b(n)| after separating every n.

9. **Threshold and moving z.** In (12)–(13), shifting only by η=δlog(2u)/log z keeps the contour in the strip if δ is sufficiently small. In the intermediate regime log u/log z=o(1/√L), so the full constant in front of u log u is permissible. The adaptive lower construction keeps each product in its logarithmic interval and excludes at most r previously used primes. The last prime is ≤z by the chosen r, and s>X/K ensures the label s admits no further prime >z. The resulting lower count survives any sign cancellation in the remaining cells. For (14) the product d p uses p strictly larger than every prime in d. Its residue table remains periodic in p, and repeated largest primes cost O(X/z). For (15), w=exp((L log L)^(2/3)) gives v log v∼(L log L)^(1/3)/3. Partial summation with a fixed z for the positive populations may extend to prefixes <z by zero. The long-kernel application needs only bounded variation, as in §8.

In summary, the signed row has an actual saving at every fixed population and for arbitrary joint labels. The saving is not a fixed power. The same method fails to yield the absolute-prime gap for the mass row. The following refinement concerns the supremum over labels only.

## Strengthening the joint-cell result

Let L=log X, y=log z, u=L/y, and 23≤z≤X. Put

    S(X,z) = Σ_{n≤X, all p|n ⇒ p≤z} |b(n)|.

Define E_c(X,z) to be the supremum over all |J|≤1 of the modulus of the sum of b(n)J(s_z(n),n mod c,k_z(n)) through X **restricted to n with a prime factor exceeding z**. The large factor need not occur to exponent one. For every A>0 there is H_A such that, uniformly over all c≥1,

    y ≥ H_A √L log L  ⇒  E_c(X,z) ≪_A √c L^−A S(X,z).                 (16)

Consequently the total variation of the joint cells at c=1 equals S(X,z)(1+O_A(L^−A)). The same holds for the zero population, since the full smooth contribution consists of one integer per small-part label, and the possible nonunit rough part changes the sum of cell moduli by at most E₁. The entire positive population has variation O_A(L^−A S(X,z)). This applies whenever u log u=o(√L), giving more than the logarithmic equivalence (13) in the range there. It does not estimate the signed long row at a logarithmic-power cutoff z.

### Step 1. Small u

For 1≤u≤L^(1/4) the adaptive construction of Strip §9 gives

    S(X,z) ≥ X exp(−O(log L + u log(2u))).

Its proof is directly a lower bound for smooth numbers with |b|≥1. Equation (14) bounds the positive populations, with log saving δ√y≥δ L^(3/8). The nonunit rough part with no positive population costs O(X/z), since some p>z then divides n to exponent two, |b(p²)|≤1 and |b|≤m. This proves (16) in this range. In the remaining steps assume

    L^(1/4)≤u≤√L/(H_A log L),

so y≤L^(3/4) as well.

### Step 2. The actual smooth size

Use W(s)=∏_{p≤z} U_p(p^−s) with U_p the absolute inverse polynomial. There is a unique real σ such that −(log W)′(σ)=L. Let s₀²=(log W)″(σ) and ξ=(1−σ)y. Then

    ξ = log u + log log u − log(2/3) + o(1),
    s₀² ∼ L y,         S(X,z) ∼ X^σ W(σ)/(σ s₀ √(2π)).                (17)

Here is the required modification of [Discrete](Discrete.md). Endow the finite smooth support with weights |b(n)| n^−σ/W(σ). The mean of Y=log n is the negative log derivative, and the variance is the second log derivative. For ξ=log u+log log u+O(1), both prime-power errors in the mean and variance are bounded by absolutely convergent sums since σ→1. The first-order prime estimate Σ_{p≤t}|a(p)|log p∼(2/3)t and partial summation yield

    E Y ∼ (2/3) y exp(ξ)/ξ,       Var Y ∼ y E Y.

For the first identity integrate t^−σ from 2 to z. The portion below √z is negligible by the Chebyshev bound and the factor exp(−ξ/2). The remaining relative error tends uniformly to zero by partial summation. For the second identity the factor log p is asymptotic in the weighted mean to y, by discarding p<z^(1−ε) for each fixed ε. This brackets the desired mean and gives the displayed value of ξ by varying its bounded additive constant. Strict monotonicity of the mean in σ gives uniqueness.

For the local limit, near |t|≤1/(4y) the independent-copy Gaussian bound and Taylor limit in Discrete hold because y/s₀∼u^−1/2→0. For larger frequencies up to any fixed B>0 the single interval (z/2,z] need no longer contain enough tilted mass. Instead take the log interval [y−y/ξ,y]. On this interval, with P=exp(y−y/ξ), one has

    Σ_{P<p≤z}|a(p)| p^−σ (1−cos(t log p))
      = (2/3) ∫_{y−y/ξ}^y e^((1−σ)v)(1−cos(tv)) dv/v
        + O_B(e^ξ exp(−c₁√y)).

This follows by partial summation against the quantitative estimate [Critical (9)](Critical.md). The differentiated weight x^−σ(1−cos(t log x))/log x is O_B(x^(-σ−1)/log x) there, giving the stated error including endpoints. The continuous integral is bounded below by a constant times

    (e^ξ/ξ) min(1,(t y/ξ)²) ≫ u/ξ²,

since on any interval of length h the average of cos(tv) is at most |sin(th/2)/(th/2)|. The minimum bound follows from the Taylor expansion at zero, compactness away from zero and decay at infinity. The probabilities at a prime of valuations zero and one are ≫1 and ≫|a(p)|p^−σ respectively. Hence the independent-copy formula gives the bound exp(−c₂u/ξ²) for the centered characteristic function on 1/(4y)≤|t|≤B. This dominates every fixed inverse power of L because u≥L^(1/4). Applying the compact Fourier tests and unit-interval argument of Discrete with scale σ instead of σ−1/2 gives (17), including the sharp endpoint. Notice the change of scale because the desired sum has no square-root denominator.

In particular S(X,z)≫ X exp(−ξu)/L since W(σ)≥1 and s₀≪L. Here ξu≤2√L/H_A for large X. This proves (16) trivially for c>exp(√L) by |b|≤m and H_A sufficiently large. We may henceforth assume c≤exp(√L), so every prime dividing c is ≤z.

### Step 3. Approximate the logarithm on the full moving rectangle

Set T=exp(√L) and δ=d₁/√L with d₁>0 sufficiently small. For |t|≤2T², c≤T the height parameter of Strip §2 is ≤5√L. We may thus take d₁ so small that Re s≥1−3δ lies in its zero-free region with the uniform branch bound |log Fχ(s)|≪log(2L) there. The rectangle and its right extension are simply connected and the branch on the right is prescribed by the Euler sum. Increase H_A so that 1−σ=ξ/y≤δ. For w with σ≤Re w≤1+1/L and |Im w|≤T², I claim uniformly

    log Fχ(w) + Σ_{p≤z} log P_p(χ(p)p^−w) ≪ L² exp(−δ y).             (18)

To verify this, integrate log Fχ(w+s) z^s K(s) on Re s=2δ with K the averaged kernel of Strip §3 using T. The Dirichlet coefficients of log Fχ have modulus ≤2 and are supported on prime powers, with absolutely convergent norm O(log(2/δ)) on Re(w+s)≥1+δ by the Euler product. Thus this recovers its averaged sum through z. Averaging changes the sharp sum by O(z^(1−σ)/T+z^−σ). Truncate the integral at height T², costing O(z^(2δ) log(2/δ)/T) by the large-height kernel bound. Move to Re s=−δ, crossing only the kernel pole at zero of residue one. On the horizontal segments the cost is O(z^(2δ) log(2L)/T³). On the new line

    |K(s)| ≪ min(1/|s|, T/(|s| |s+1|)),

directly from the two numerator bounds since −δ≥−1/4. Its integral through T² costs O(log(2T/δ)). Thus the displaced integral costs O(L² exp(−δ y)). All earlier errors fit this estimate because y≤L^(3/4) gives δy=o(√L). Finally the missing terms p≤z, p^j>z of the complete local logarithms have exponent j≥2 and total O(z^−1/4), by inserting (p^j/z)^(1/4) into the tail at σ≥7/8. This proves (18).

### Step 4. Remove the smooth contribution before taking absolute values

First keep a table J independent of k and mark by λ^k with |λ|≤1. In the notation of Strip (9)–(10), all p|c are already small, so the Dirichlet series restricted to a nonunit large part is exactly

    Σ_{χ mod c} Aχ(w) (Gχ(w)−1).

The term 1 represents the empty large part, including the unit of the Dirichlet convolution. Parseval gives the sharper estimate Σ|Aχ(w)|≤√c W(σ) throughout the rectangle because we may retain the actual absolute local polynomial. By (18) the first two factors of (10) combine to exp(O(L² exp(−δ y))), uniformly in λ. The remaining large product differs from one by O(z^(1−2σ)) by its quadratic error. Choosing H_A sufficiently large gives

    sup |Gχ(w)−1| ≪ L² exp(−δ y).

Apply the same sharp-cutoff contour as Strip §3 at X, moving to Re w=σ with height T². The new line costs O(√c X^σ W(σ) L³ exp(−δ y)). The horizontal pieces, right tails and unsmoothing together cost O(X L²/T + √X), since the horizontal bound can use √c≤T^(1/2), W(σ)≤exp(O(u+log L))=exp(o(√L)), and the kernel there is O(T^−3). To check the W bound, partial summation with Chebyshev gives Σ_{p≤z}p^−σ≪log(2y)+e^ξ/ξ by splitting ∫ e^((1−σ)v)dv/v below and above v=1/(1−σ) and integrating the upper portion on dyadic distance from its endpoint, or directly comparing ∫₁^ξ e^r dr/r to e^ξ/ξ.

Project onto each exact k on |λ|=1 and use its own table J. The O(L) projections cost one further power of L. Divide by (17) and use s₀≪L, δy≥d₁ H_A log L and S(X,z)≫X exp(−2√L/H_A)/L. This proves (16) with any prescribed A after increasing H_A. In particular hyperbolic or geometric boundary terms have not been absorbed in a relative statement without a lower estimate at the same cutoff.

## Sharpness checks and the moving shell

**The modulus in (B).** A uniform improvement replacing c^(1/2+ε) by √c while preserving a fixed stretched exponential for every c is impossible. At integer X=c choose h separately on each occupied residue to recover |q(n)| on n≤X. The occupied residues are distinct. Split primes alone give Σ|q(n)|≫X/log X by the fixed-ratio interval argument of Strip §9. This exceeds X exp(−κ√log X) for every fixed κ>0 eventually. This explains why the interpolation or a modulus restriction matters.

**Compatibility with the moving exponent in [delete/Endpoint](../delete/Endpoint.md).** Let L=log Z and J≥1 be fixed. The exact shell budget √Z b_scale^49 equals Z^σ₀ at

    σ₀=1/2+49 log b_scale/L,       κ=1/(1−σ₀)
      ∈ [(2J+102)/(J+2), (2J+98)/J].

This is a compact interval strictly inside (2,∞) depending on J. All arguments of [Endpoint (5)](Endpoint.md), [Critical (7)](Critical.md) and [Discrete (12)](Discrete.md) are uniform on such an interval. The reasons are as follows.

- The saddle variable d=1−σ stays separated from 0 and 1/2. The second- and higher-power sums and the large-prime correction are therefore uniformly bounded. Weighted prime partial summation on t≥√z keeps a common stretched exponential, and the part below √z gains a fixed power. The constants in the repeated integral expansion use only bounded reciprocal powers of d.
- For z=C L^κ with C near C₀(κ)=(2eκ)^(−κ), C stays in a compact subinterval of (0,∞). Here y=log z≍_J log L. The mean, variance, bracket and displacement estimates have common upper and lower constants on this interval. The Fourier bound exp(−c L/y⁷) of Discrete is uniform, and both tail exponents σ−1/2 and 1−σ stay positive with fixed margins. The bounded-variation kernel constants in the Abel step do not depend on κ.
- The signed parity correction uses the local absolute polynomial U_{1p}² at small primes and V_p(T²) at large ones, while the mass small polynomial U_{0p}² dominates it coefficientwise. For arbitrary small labels the common **majorant** persists by the convolution triangle inequality. Equality with the absolute correction need only be claimed for unlabelled small factors. The e>X main-term contribution uses the decaying X/e side of the two-sided envelope, not a sharp truncation at X.

Hence the pointwise moving cutoff

    z=C₀(κ)L^κ exp(−(κ/2+η)/(log L)²)

is admissible throughout the shell with fixed η>0 and M=1, including the lower edge where κ=(2J+98)/J. The deeper integer threshold in Discrete is valid with this same moving κ and delivers little-oh uniformly. The statement presumes each whole row uses its own fixed z at the chosen outer scale Z. One may not recompute z at each prefix inside Abel summation. The one-sided surviving test must use the same moving cutoff. This is a transfer of the discarded-row cost, not a comparison of the surviving populations for different cutoffs.

## Source and supplier check

The refreshed discovery on FieldTarget.CylinderThesis.Ellipse.Product.inverse in erh437 first identified E31.Mass.prime_value in [Mass31](../mass/Mass31.lean). Given an odd integer prime and inertness, EllipsePrimeLaw.from_inert supplies Rule p (true,0). EllipseInverse.first_regular reads off the two traces. The caller still needs the Legendre value from reciprocity and separate treatments of 2, 23 and splitting to conclude m(p)=1+ε(p). That finite recognition does not provide the twist strip. The Night query “zero free region logarithmic derivative” returned no previews. The engine query zeroFreeRegion led to the historical FinalZFR.lean preview for Formalism.ZF.zeroFreeRegion, whose local zero expansion is assembled for zeta. It does not directly accept the discriminant −23 twists or the 2/3 trace gap. These are scoped observations on the inspected sources, with no novelty claim. The proof above uses the arguments in the named local sources and checks the extra estimates explicitly.
