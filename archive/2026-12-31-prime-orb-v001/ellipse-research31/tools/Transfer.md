# From the mixed one-sided shell test to the exact positive window

Written conditional theorem for the two discriminant −23 form series. No zero-location hypothesis or external ERH conclusion enters the implication. The new input would have to be an actual arithmetic upper bound at all the indicated scales. No such bound is assumed available. No fresh Lean builds.

## Statement and quantifiers

Use the two rows of [Long](../../ellipse30/Long.md), Aᵢ(s)=−Fᵢ′(s)/Fᵢ(s) with coefficients Λᵢ(n). Write T=(Λ₀−Λ₁)/6, I=(Λ₀+2Λ₁)/6, and H=(1−r)T+r I. For θ the positive fixed point of cos, or θ=1, set

    λ=(θ²−4θ)/(2+θ²),     r=(1+λ)/3,     6H=Λ₀+λΛ₁.

Fix an integer J≥100000, q>1 integral, κ≥0, and A a fixed nonnegative real. Suppose

    κ < 49(2J+102)/(2J+98).                                         (a)

Use arbitrarily small positive widths h. For each such h choose one nonnegative smooth density ρ of integral one compactly supported in (0,h), W(t)=ρ(−log t)/t. The choice can depend on J,h, but must work unchanged for all sufficiently large b=q^v, v integral, and all real Z in [b^(2J+98), b^(2J+102)]. Assume uniformly there

    Dλ(Z) := ∑ₙ 6H(n) W(n/Z) − Z ≤ C √Z b^κ (log Z)^A.               (b)

C and the starting scale may depend on all fixed data. A subpower factor Z^o(1) is also allowed. More generally one fixed W suffices if its Mellin transform misses no possible nonreal pole in α<Re s≤1, where α=1/2+κ/(2J+102). The family version avoids constructing such a W.

Then for every fixed c>0 and every σ with

    α < σ < 1/2+49/(2J+98),

all sufficiently large natural b, unrestricted by q, satisfy

    excess(b^(2J+100),b,c) ≪_{J,σ,c} b^{−(2J+98)(1−σ)} log² b = o(b^(−J)).   (c)

For κ=49 take σ=1/2+49/(2J+100). This gives b^(−J−98/(2J+100)) log² b. Even κ<49+196/(2J+98) is admissible. The strict inequality in (a) pays for all fixed log losses. There is no claimed endpoint version.

Consequently, imposing (b) for every such J gives exactly [PhaseSigned29.WindowBound](../../phase-signed29/PhaseSigned29.lean#L241), with C=1 eventually for each P, and then [strict_of_window](../../phase-signed29/PhaseSigned29.lean#L245) gives StrictSigned with q=2. In fact a cofinal set of input J with fixed κ suffices, since α can then be made closer to 1/2 than each target threshold. One fixed J suffices for its own windows at κ=49. The cases θ=1 and θ=Dottie are alternative sufficient conditions.

The original turn-only Long (5) has θ=1, κ=49. There one first uses Long (1),(4) at the unlabelled test and the rapidly decaying lower tail, to get (b) with error O(Z^{1/2+o(1)}). No general right to replace that particular combination by a different mixture is implied.

## 1. The shells actually cover a half-line

For arbitrary large Z choose v=ceil(log Z/((2J+102)log q)). Then b=q^v≤q Z^{1/(2J+102)}, and b^(2J+98)≤Z eventually since J,q are fixed and the exponent gap is 4. Thus (b) gives Dλ(Z)≤Cε Z^(α+ε) on a whole half-line for every ε>0. Using the lower shell endpoint to eliminate b would lose the strict power margin. Control at isolated centers alone does not give this argument.

If admissibility is formulated by actual regular scales rather than just b^J=q^u, choose input h with h<1 and Jh²<2, independently of the target c. For every large b=q^v put m=b^J, u=vJ, L=[1,q], core=[1+2m^(−100),q−2m^(−100)]. Multiplication by integral powers of q puts every positive number in L. The log length loss is O_q(m^(−100))<m^(−3) and the required buffer holds. Inside [−log b,log b] place ceil(h log m) consecutive log intervals of length h. The count is at most h⁻¹ log m and total length at most Jh² log b+h≤2log b eventually. Exponentiate to obtain H-band data. These meet [Scale](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L34) and [Band](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean#L21). Input (b) must hold for every Z in each resulting shell, with no additional hypothesis of prime excess, successful activation or other unproved event.

## 2. Real-axis check and the one-sided Mellin argument

For completeness take a=2π/√23 and Θᵢ(t)=∑_{n≥1}aᵢ(n)exp(−ant). The adjugate binary form is a quarter-turn of the original. Poisson summation on the two scaled determinant-one lattices and splitting the Mellin integral at 1 give

    a^(−s) Γ(s) Fᵢ(s) = ∫₁^∞ Θᵢ(t)(t^(s−1)+t^(−s)) dt − dᵢ/[s(1−s)],

with d₀=3/2, d₁=0. This agrees with [Dottie](Dottie.md) after dividing both sides there by two. For real 0<s<1, let x=exp(−at)≤exp(−a)<0.28. The Euler table gives |aᵢ(n)|≤τ(n)≤n and aᵢ(1)=1. Thus Θ₁≥x(2−(1−x)^(−2))>0, including at s=1 in the integral. The positive mass integral is at most 2/(a(exp(a)−1))<1 whereas d₀/[s(1−s)]≥6. So F₀ has no real zero here and has a simple pole at 1. F₁ has no real zero here or at 1. Absolute Euler products handle s>1. This is the real part of the needed arithmetic low-strip input, independently of any identification of generic cosine roots with L-function zeros.

For Re s>1 the Mellin transform over Z≥1, with measure Z^(−s−1)dZ, is exactly

    D̂λ(s)=Ŵ(s)(A₀(s)+λ A₁(s))−1/(s−1).

Indeed W is supported below 1, so no omitted Z<1 term occurs in the series. Since Ŵ(1)=1, the apparent pole at 1 cancels. Fix β>α with β<1. On [Z₀,∞) the function Cβ Z^β−Dλ(Z) is nonnegative. Its Mellin integral converges initially to the right of 1 by the Euler coefficients. After subtracting the finite initial integral its continuation has no real singularity above β by the preceding paragraph.

Here is the precise Landau step. If the real convergence abscissa a₀ exceeded β, the continuation would be analytic on a disk around a₀. Taylor-expand at a real point slightly to its right. At a slightly smaller real point left of a₀ still inside the Taylor radius the series for the nonnegative integrand has terms given by the integrals of the nonnegative powers of log Z divided by factorials times the positive displacement powers. Monotone convergence would give convergence there, a contradiction. Hence D̂λ is holomorphic on Re s>β. Let β decrease to α. No lower bound on Dλ was used.

If ρ*=u+it were a pole of A₀+λA₁ in Re s>α other than 1, choose the input width h so small that |t|h<π. The integral Ŵ(ρ*)=∫ρ(v)exp(−(ρ*−1)v)dv has strictly positive real part after multiplication by exp(ith/2). This contradicts holomorphy for that fixed test. This order of quantifiers requires no uniform dependence on h. Thus the combined logarithmic derivative has no poles in Re s>α except the prescribed pole at 1.

At a nonreal candidate zero with multiplicities m₀,m₁ the combined residue is −m₀−λm₁. Dottie θ is transcendental, since otherwise exp(iθ) would be algebraic by X²−2θX+1=0, contradicting [Lindemann](../../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean#L228). Rational λ would give a nonzero quadratic or linear equation for θ. Thus both mᵢ vanish for the Dottie mixture. For θ=1 the residue is m₁−m₀ and equal multiplicities can survive. In both cases the needed turn derivative A₀−A₁ is holomorphic to the right of α apart from its simple pole at 1. No assumption of disjoint zeros is required.

## 3. Unsmoothing without assuming separate zero-free regions

Let G=A₀−A₁. On σ≤Re s≤2, |Im s|≥4, one has G(s)≪_σ log(2+|Im s|). Here are the details covering the possible common zeros. Each Fᵢ is polynomially bounded on the fixed strip [1/4,15/4]. On the right edge this follows from absolute convergence. The displayed theta identity at s and 1−s gives the functional equation. Apply that identity first on the wider strip [−7/4,15/4], using Stirling on the left edge and absolute convergence of Fᵢ(1−s). Inside, the theta representation gives at most exponential growth after clearing the pole. Divide by a high power of s+3 and apply the maximum principle with exp(εs²), then send ε to zero. This supplies the polynomial bound.

In the disk of radius 7/4 about 2+it the center modulus is bounded below by the absolutely convergent Euler product. Jensen gives O(log(2+|t|)) zeros through radius 13/8. Divide by all these factors with multiplicities. Each removed factor has modulus at least 1/8 on the outer circle, so the analytic quotient is bounded there and inside by a fixed power of 2+|t|. Its center value is bounded below by an inverse power. Take a logarithm inside the 13/8 disk, subtract its center value, and apply Borel–Carathéodory and Cauchy on two intermediate radii above 3/2. Its derivative on radius 3/2 is O(log(2+|t|)). Thus each logarithmic derivative is a sum of 1/(s−ρ*) over the removed zeros plus that error. Subtract the expansions using identical disks. Terms with Re ρ*>α cancel with multiplicity. Every remaining denominator is at least σ−α in modulus. This proves the bound also at removable singularities.

Let Ψ(x)=∑_{n≤x}(Λ₀−Λ₁)(n). For x a large half integer, start Perron at 1+1/log x and truncate at height x. The elementary truncated step integral has error bounded by a constant times (x/n)^(1+1/log x) min(1,1/(x|log(x/n)|)). Its sum against O(log n) costs O(log² x), by absolute summation outside [x/2,2x] and the half-integer spacing inside. Move to Re s=σ. The residue at 1 is x. The two horizontal integrals cost O(log x), and the vertical integral is O_σ(x^σ log² x), using compactness on the bounded-height portion. Rounding extends this to all sufficiently large real x:

    Ψ(x)=x+O_σ(x^σ log² x).

This argument uses the combined derivative throughout. Invoking separate prime-number bounds for θ=1 would be unwarranted in the presence of common zeros.

## 4. The actual prime mask

The Euler table has Λ₀−Λ₁=3 log p on turn powers p^j with 3∤j and zero otherwise. At p>23 the turn condition is precisely positive representation count by 2x²+xy+3y², because a₀(p)−a₁(p)=3B(p)/2. Higher powers cost O(√x log² x) even by summing over integer bases and all exponents. Thus for the exact [represented](../../phase-signed29/PhaseSigned29.lean#L15) predicate,

    P(x)=∑_{p≤x, represented} log p = x/3+O_σ(x^σ log² x).

Now b is any sufficiently large natural, X=Xval(b,b^J)=b^(2J+100), y∈[−2log b,2log b] and Y=X exp y. The prime cutoff floor(X b²) omits no prime ≤Y. The closed indicator at y is equivalent to Y exp(−c)≤p≤Y. Integrating dP(t)/(2t) on this interval gives c/6+O_{c,σ}(Y^(σ−1)log²Y) by partial summation, including at most O_c(log Y/Y) for the closed left endpoint. Replacing 1/p by 1/(p−1) costs O_c(log Y/Y) by comparison with the sum over all integers. Thus the pointwise absolute discrepancy, and hence the positive part, satisfies this bound for every y, including jumps.

Integration uses the actual decay in y. The integral of Y^(σ−1) over this box is bounded by b^{−(2J+98)(1−σ)}/(1−σ). Also log Y≤(2J+102)log b. This proves (c) directly with its two logarithms. In particular b^J excess tends to zero. For every measurable mask inside the box, including the data-dependent region where the window exceeds c/6, its signed integral is bounded above by this same excess. This proves the precise consumer statement before passing to the strict large-scale consequence.

## Why the intermediate analytic argument is necessary

For 0<r<1 take model densities t(y)=1/6+a sin(y/c), i(y)=1/6−a(1−r)sin(y/c)/r with 0<a<min(1,r/(1−r))/6. Both are positive. Their mixture is constant even pointwise. The t-density integrated on [y−c,y] has oscillating discrepancy 2ac sin(1/2)sin(y/c−1/2), with positive-part integral growing linearly in box length. For r=0 the same oscillation has zero signed average on full periods and positive average after masking. These are counterexamples to purely linear or positivity arguments, not arithmetic examples satisfying the pole and Euler inputs above. The analytic passage exploits actual logarithmic derivative residues, real-axis regularity and full shell coverage.

The [OpenAI source comparison](../openai/LeanPaths.md) distinguishes selection of a class with nonzero residue and a finite amplification cost. Here the irrational combination separates two fixed multiplicities and Landau uses a full half-line of scalar bounds. The argument supplies neither that half-line estimate nor an independent gain coefficient. It does not infer a new prime bound from a formal selector.

## Fixed-test variant and evidence

A single W whose transform is zero-free off Re s=1 suffices here. On Re s=1 use the elementary Euler argument for F₀F₁². Its logarithm has nonnegative Dirichlet coefficients in Re s>1 directly from the local table. Its pole at 1 is simple by the real-series check above. Applying 3+4 cos u+cos(2u)≥0 inside its logarithm gives |F(x)|³|F(x+it)|⁴|F(x+2it)|≥1 for this product F and x>1. A zero at 1+it, t≠0, contradicts the inequality as x decreases to 1. Both factors are regular there. This handles all possible missed nonreal poles on that line.

[Audit of the exact consumer](TransferAudit.json) at lib-phase-signed29-181d308193, revision 9b3e5d26ec1e7dfd9a8c76c3dad7074c82fe7bcc4b3db97a88da1a7e5ecff38e, found the WindowBound, strict_of_excess and forced paths. The loaded full graph reached 36,174 names with 0 missing and standard graph axioms. Back edges are flagged. This audits the consumer of the mathematical estimate, not a formalization of the argument in this note.

The [first discovery bridge](TransferPriorsearch.json) suggested PhaseSeries29.ordinary_of_series supplying PhaseOrdinary29.OrdinaryIntervals to PhaseOrdinary29.arithmetic inside PhaseCombine29.routes. It requires SeriesBound and thus does not by itself discharge the estimate (b) or the positive mask. The [prior bridge audit](TransferPrioraudit.json) found both paths but truncated at 14,999 names. The distinct [history](TransferPriorhistory.json) and [equivalence check](TransferPriorequivalents.json) concern strict_of_window.
