# The critical cutoff and its first displacement

This is a written refinement of [Endpoint.md](Endpoint.md), with the same notation. It determines the first nonzero correction when B=1/e. The proof uses only the positive logarithms, Euler factors and half-plane estimates already obtained there. All constants below may depend on the fixed exponent κ>2. Uniformity in C is on any fixed compact subinterval of (0,∞), so C may vary with X.

Let L=log X, z=C L^κ, y=log z, σ₀=1−1/κ, B=j d_i κ C^(1/κ), λ₀=log B. Then

    log T_{ij}(X,z) = (σ₀−1/2)L + (L/y) ·
       [ 1+λ₀ + κ(1+λ₀)/y + κ²(λ₀+2)²/(2y²) + O(y^−3) ].          (7)

At C=(ej d_i κ)^(−κ) this is larger than the leading power's logarithm by (κ²/2+o(1)) L/y³. The same holds for the absolute parity correction with j=2 since multiplying by a power of log X changes (7) within its error. This is a limitation of the unsigned estimate. It is independent of how the final coupled long sum behaves.

## A quantitative prime estimate

We give details because little-oh in the first-order prime mean alone does not justify (7). In the notation of Endpoint.md, use H=M or H=M A₁. In Re s≥3/5 and |Im s|≥1 one has |H(s)|≪(1+|s|)² directly by the partial summation integrals there. At s=2+it the Euler series for log H converges absolutely with a bound independent of t. Thus |H(2+it)|≫1.

**Local derivative.** Fix |t|≥4, write w=s−(2+it) and R=7/5. Remove all zeros in |w|≤5/4, with multiplicities, by dividing H by the factors

    B_a(w) = R(w−a)/(R²−conj(a)w),

where a is the translated zero. These factors have modulus one on |w|=R, and there are finitely many zeros by analyticity. The quotient V is holomorphic on the closed disk in the sense of extending to a neighborhood. By the maximum principle |V|≤C(2+|t|)². Its value at zero has modulus at least a fixed constant times (R/(5/4))^N where N is the number removed, so N≪log(2+|t|). On |w|<5/4, V has no zeros. An analytic branch f=log(V(w)/V(0)) with f(0)=0 satisfies Re f≤D for D=C′log(2+|t|)>0. The map f/(2D−f) has modulus ≤1. Schwarz's lemma bounds its modulus by |w|/(5/4). Thus |f|≪D on |w|≤6/5, and Cauchy's estimate gives |f′|≪D on |w|≤11/10. Restoring the factors gives, away from poles,

    H′(s)/H(s) = Σ_{|a|≤5/4} 1/(w−a) + O(log(2+|t|))              (8)

on that last disk. The sum ranges over the removed zeros. The derivatives of the logarithms of their denominators cost O(1) each since R²−(5/4)(11/10)>0.

**Boundary region.** Write U=log(2+|t|). Since the logarithmic derivative coefficients of −H′/H are nonnegative, the same trigonometric inequality as in Endpoint.md shows for σ>1 that

    0 ≤ −3H′(σ)/H(σ) −4 Re H′(σ+it)/H(σ+it) − Re H′(σ+2it)/H(σ+2it).

Every term 1/(w−a) in (8) has nonnegative real part on this vertical line because all zeros have real part ≤1. If β+it were a zero with β≥1−b/U, take σ=1+d/U where d is a sufficiently small positive constant and b=d/10. This zero is inside the removed disk. Using the simple pole at 1 and (8) at both heights, division by U gives

    0 ≤ 3/d − 4/(d+b) + O(1),

impossible for small d with an absolute implied constant independent of d. The compact portion of the line is handled by boundary nonvanishing and the pole at 1. Thus for some c>0 the region Re s≥1−c/log(2+|Im s|) has no zeros of either H.

**Averaging then taking differences.** Put D(s)=−H′(s)/H(s) with Dirichlet coefficients Λ_H. For x large, T=exp(√log x), σ₁=1+1/log x and σ₂=1−c′/log(T+3), choose c′>0 sufficiently smaller than c. On the segment Re s=σ₂, |Im s|≤T, and the two horizontal segments joining it to σ₁±iT, we have D(s)≪log²(T+3). Indeed (8) has O(log T) terms, each at distance ≫1/log T from its zero by the region just proved, including zeros at heights up to T+5/4. On bounded heights separate the pole 1/(s−1) on a fixed neighborhood of the boundary line. On Re s=σ₁ the positive coefficient series gives |D|≤D(σ₁)≪log x.

By absolute convergence,

    Σ_{n≤x} Λ_H(n)(x−n) = (1/(2πi))∫_{Re s=σ₁} D(s) x^(s+1)/(s(s+1)) ds.

For an individual term the scalar kernel with w=x/n is x times the integral of w^s/(s(s+1)), normalized by 2πi. Closing to the left when w≥1 gives x(1−1/w) by residues at 0 and −1. Closing to the right when w<1 gives zero. The added semicircular arcs centered at σ₁ contribute O_w(1/radius) since |w^s| stays bounded on the respective arcs. The tail of the original integral above height T in absolute value costs O(x² log x/T). Moving the remaining contour to σ₂ gives x²/2 from the pole and errors

    O(x² log² T/T² + x^(1+σ₂) log² T) = O(x² exp(−c₁√log x))

for some c₁>0. The vertical bound uses integrability of 1/(1+t²). The summands on the left have nonnegative slopes, so the forward and backward differences at increment h=x exp(−c₁√log x/3) bound Σ_{n≤x}Λ_H(n) from above and below after division by h. Consequently this sum is x+O(x exp(−c₂√log x)) for some c₂>0. Combining the two choices of H and removing prime powers as in Endpoint.md gives

    Σ_{p≤x}u_i(p) log p = d_i x + O(x exp(−c₃√log x)).              (9)

This is still far weaker than a power saving. The argument is provided to track the precision needed at the critical constant.

## The saddle calculation

Use the finite distribution in (6) of Endpoint.md, with σ=σ₀+λ/y, d=1−σ and λ bounded. For any fixed integer N>0, (9) and partial summation give

    E Y = j d_i z^d/d + O_N(L y^−N),
    log W = j d_i ∫₂^z t^(−σ) dt/log t + O_N(L y^−N).

For clarity, the prime terms are obtained by integration against the step function in (9), with weights t^(−σ) and t^(−σ)/log t. In partial summation the contribution below √z is O(z^(d/2) log z) and the error above √z has an extra exp(−c₄√y) by (9). Both are absorbed, as are the bounded higher local powers. Integrating by parts three times gives

    ∫₂^z t^(−σ) dt/log t = (z^d/(d y)) [1+1/(d y)+2/(d y)²+O(y^−3)].

Here d stays bounded away from 0. The last integral with denominator log⁴ t is bounded by splitting at √z.

Use λ=λ_L satisfying E Y=L−L^(3/4) as before. Chebyshev concentration and the upper tilt bound together give

    log T_{ij}=(σ−1/2)L + log W + O(L^(3/4)).

This error is O_N(L y^−N) for all fixed N. From the mean equation

    B exp(−λ)/(1−κλ/y) = 1 + O_N(y^−N).

Taking logarithms, expanding −log(1−κλ/y), and substituting twice gives

    λ=λ₀+κλ₀/y + κ²(λ₀+λ₀²/2)/y² + O(y^−3).

In the integral expansion replace j d_i z^d/d by L up to the same arbitrary logarithmic precision. Thus

    log W=(L/y)[1+κ/y+κ²(λ₀+2)/y²+O(y^−3)].

Adding the λ term gives (7). The upper bound alone is obtained at this same tilt. In particular the optimized Euler product in the mass majorization has exactly this expansion when multiplied by X^(σ−1/2).

## Near-critical improvement in the shell

Take κ=κ*=(2J+102)/(J+2), X=Z in the coupled test. Put C₀=(2eκ)^(−κ). For any fixed η>0 one may take

    z = C₀ (log Z)^κ exp(−(κ/2+η)/(log log Z)²).

In fact for the mass row j=2 and i=0 this gives λ₀=−1−(κ²/2+κη+o(1))/y². The term in brackets in (7) is therefore (−κη+o(1))/y². Use the corresponding mass tilt in the two full products of Endpoint.md. Its first factor has log cost given by that saddle calculation, and the large-prime product remains bounded. At the same tilt the signed small product is no larger coefficientwise since u₁(p)≤m(p)=u₀(p) and the quadratic absolute coefficients agree. Consequently the errors in both rows are bounded by

    O_W(M√Z b^49 exp((−κη+o(1)) L/y³)),

where L=log Z and y=log z. This follows from Z^σ₀≤√Z b^49. In particular the endpoint test permits a factor in front of (log Z)^κ approaching the critical C₀. With κ/2−η in place of κ/2+η the exponent changes sign in the mass small positive cost. These conclusions concern discarded blocks only. They neither assert optimality over other decompositions nor give the missing one-sided estimate on the retained rows.

## Implicit cutoff beyond any fixed logarithmic expansion

For greater precision choose κ>2 and a fixed pair i,j. Put a=j d_i and C₀=(eaκ)^(−κ). Work between z=C₀ L^κ/2 and z=2C₀ L^κ. For each such z let d(z) solve

    a ∫₂^z t^(d−1)dt = L,

and put

    Φ(z) = (1/κ−d(z))L + a ∫₂^z t^(d(z)−1)dt/log t.

The first integral is strictly increasing in d and spans (0,∞). Substitution d=1/κ−λ/y and the mean estimate show d(z)=1/κ+O(1/y) uniformly. The derivative terms in d cancel, so

    dΦ/d(log z) = a z^d/log z ∼ L/(κ log z).

Moreover for some c>0,

    log T_{ij}(X,z) − (σ₀−1/2)L = Φ(z) + O(L exp(−c√log L)).          (8a)

The same accuracy holds for the upper product at σ=1−d(z), without any implicit local prime sums in the choice of σ. In detail, (9) bounds the errors in the two partial summations by O(L exp(−c′√log L)) uniformly on the entire bounded λ interval. This follows by the same split at √z, retaining the exponential error instead of relaxing it to inverse logarithmic powers. At the actual lower-bound tilt with E Y=L−L^(3/4), the integral mean is therefore within O(L exp(−c′′√log L)) of L. Its derivative with respect to d is ≍L log z throughout that interval by integrating t^(d−1)log t. The difference of the two d values is O(exp(−c′′√log L)/log z). The derivative of the surrogate cost with respect to d is O(L), so using d(z) changes its value within the stated error. The same reasoning immediately gives the upper-product claim.

At the two ends of the interval Φ has opposite signs by (5) and (8a). Let z₀ be its unique zero. This implicit threshold contains the entire inverse-logarithmic expansion. In particular if θ=exp(−(log L)^(1/3)) then at z=z₀ exp(±θ),

    log T_{ij} − (σ₀−1/2)L = ±(1+o(1)) θ L/(κ log z₀).

The error in (8a) is smaller than this displacement since exp(−c√log L) log z₀=o(θ). In the mass case i=0,j=2 the lower cutoff z₀ exp(−θ) is admissible for the same coupled discarded rows at M=1 by taking σ=1−d(z). Its relative distance to z₀ tends to zero faster than every fixed inverse power of log L. At z₀ exp(+θ) the small positive mass cost already exceeds the endpoint budget at the upper end of the shell. No claim is made at z₀ itself.
