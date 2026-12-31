# Exact cost of the logarithmic-square cutoff

**Written theorem.** This note concerns positive majorants produced after the periodic estimate. In the notation of [Residual.md](Residual.md), define h₁(n)=u(n) and h₂(n)=(u*u)(n). Set

    T_j(X,z) = Σ_{n≤X, all p|n ⇒ p≤z} h_j(n)/√n,     j∈{1,2}.

With L=log X, take z=κL² for any fixed κ>0, β=4j√κ/3. Then

    log T_j(X,z) ∼ f(β) L/log z,
    f(β)=β for β≤1,  f(β)=1+log β for β≥1.                       (1)

At κ=1 the full-product exponents β are 4/3 and 8/3. Retaining the actual restriction n≤X replaces these by 1+log(4/3)≈1.28768 and 1+log(8/3)≈1.98083. Thus this changes an exponential cost within the subpower range. The first is for deleting small primes, the second for the absolute correction of the signed rational parity flip. This does not establish cancellation in the unflipped long inverse.

Also, for fixed κ>2 and z=L^κ,

    T_j(X,z) = X^(1/2−1/κ+o(1)).                                  (2)

For any choice z=z(X)≥2, T_j=X^o(1) holds exactly when limsup log z/log L ≤ 2. The threshold applies to these particular positive sums. It is not a necessary condition on the signed estimate, whose terms may cancel.

## Prime mean from positive logarithms

Here is a proof using the local table and real-variable geometry, independent of any square-root estimate for primes. It is included to show exactly which information about primes is consumed. Use complex series M=D_m, A₁=D_a and the notations in Residual.md. The square-covering argument there gives

    Σ_{n≤x} m(n)=Rx+O(√x),      Σ_{n≤x} a(n)=O(√x),      R=3π/√23,
    A₁(1)>0.

For the last assertion, the finite rational certificate at N=10000 and |S(x)|≤7√x imply A₁(1)≥0.2284. Partial summation, integrating the remainders against s x^(-s−1) from 1 to infinity, continues M−Rs/(s−1) and A₁ holomorphically to Re s>1/2 by locally uniform convergence. No functional equation is needed.

Both H=M and H=M A₁ have a simple pole at 1. For Re s>1 the local series of log H have nonnegative coefficients. For M the split, inert and ramified denominators are (1−w)², 1−w² and 1−w. For M A₁ the denominators are (1−w)^4 at identity, (1−w)(1−w³) at turn, (1−w²)² at inert and (1−w)² at 23, with w=p^(−s). In particular

    |H(σ)|³ |H(σ+it)|⁴ |H(σ+2it)| ≥ 1     (σ>1),

by taking logarithms termwise and using 3+4 cos θ+cos(2θ)=2(1+cos θ)²≥0. A zero at 1+it with t≠0 would make the left side O(σ−1) as σ↓1, impossible. This only proves nonvanishing on that boundary line and to its right.

Put F=M² A₁. Its logarithmic derivative −F′/F has nonnegative coefficients Λ_F(n), supported on prime powers with Λ_F(p^k)≤6 log p by the denominators above. It has a simple pole of residue 2 at 1 and is holomorphic elsewhere on Re s≥1. The dyadic binomial bound in Residual.md gives Σ_{p≤x}log p≪x. Thus

    Ψ(x)=Σ_{n≤x} Λ_F(n) ≪ x,

since powers k≥2 contribute O(√x log x). At a prime, Λ_F(p)=(2m(p)+a(p))log p=3u(p)log p, including 23.

### The contour argument

For completeness let b(t)=exp(−t) Ψ(exp t)−2 on t≥0, with |b|≤B. Its Laplace transform on Re s>0 is

    G(s)=−F′(1+s)/((1+s)F(1+s))−2/s.

By the preceding facts this extends holomorphically across every point of the imaginary axis. Write G_T(s)=∫₀ᵀ b(t)e^(−st)dt. Fix a radius R₀>0. Integrate G_T(s)e^(Ts)(1+s²/R₀²)/s over the positively oriented circle of radius R₀ centered at zero. Integrate the same expression with G in place of G_T over the right semicircle closed by a short detour to the left of the imaginary segment. One may take the closing path to consist of the two horizontal end pieces and a vertical line at −δ, inside the domain of G by compactness. The two integrals divided by 2πi equal G_T(0) and G(0).

On the right semicircle |(G_T−G)e^(Ts)|≤B/Re s, and on the left semicircle |G_T e^(Ts)|≤B/|Re s| by integration. The vanishing numerator |1+s²/R₀²|=2|Re s|/R₀ bounds each semicircle contribution after division by 2π by B/R₀. On the fixed closing path the G integral tends to zero by bounded convergence since Re s<0 except at the endpoints and the path avoids 0. Thus limsup |G_T(0)−G(0)|≤2B/R₀. Taking R₀ arbitrarily large proves that ∫₀^∞ b(t)dt converges.

For fixed h>0 integrate exp(−t)Ψ(exp t) on [T,T+h] and [T−h,T]. Both integrals tend to 2h. By monotonicity of Ψ the first is at least exp(−T)Ψ(exp T)(1−exp(−h)), and the second at most exp(−T)Ψ(exp T)(exp h−1). Taking upper and lower limits and then h↓0 gives Ψ(x)∼2x. Removing the higher powers yields

    Σ_{p≤x} u(p) log p ∼ (2/3)x.                                  (3)

This argument follows the classical elementary contour approach to the prime number theorem. It yields a first-order asymptotic with no power-saving error. Its proof here requires neither a no-pole receiver nor a subsequent ERH conclusion.

## Concentration under a change of weights

For λ≥0 fixed, let

    W_j(λ)=∏_{p≤z} U_p(p^(−1/2−λ/log z))^j.

Normalize the summands h_j(n)n^(−1/2−λ/log z) over all z-supported n by W_j(λ). This defines a finite probability measure with independent prime valuations. Put Y=log n. At z=κL² we claim

    log W_j(λ) ∼ β exp(−λ) L/log z,    E_λ Y ∼ β exp(−λ) L,
    Var_λ(Y) ≪ √z log z.                                            (4)

For the logarithm the linear terms give j Σ_{p≤z}u(p)p^(−1/2−λ/log z). The remaining terms are O(Σ_{n≤z}1/n)=O(log z) since u(p)≤2 and u(p²)≤1. For the mean, differentiate the individual polynomials or sum the exponents directly. The same linear sum with additional log p has error O(log² z). Formula (3) and partial summation give

    Σ_{p≤z} u(p)(log p)/√p ∼ (4/3)√z,
    Σ_{p≤z} u(p)/√p ∼ (4/3)√z/log z.

For the second estimate apply partial summation with 1/log p to the first. The additional factor exp(−λ log p/log z) changes either main term by exp(−λ), since the portion p≤z^(1−η) is negligible for every fixed 0<η<1, and then η can decrease to zero. The variance bound follows from independence, valuations ≤4, probability O(p^−1/2) of a nonzero valuation, and dyadic Chebyshev. This proves (4), in particular Y/L→βexp(−λ) in probability.

For the upper bound on T_j use T_j≤W_j(λ)exp(λL/log z). The infimum of βexp(−λ)+λ for λ≥0 is f(β). For the lower bound choose λ with m=βexp(−λ)<1. The event (m−δ)L≤Y≤L has probability tending to one under the changed measure for every δ>0. On it the multiplier restoring the original weight is ≥exp(λ(m−δ)L/log z). The normalized lower limit is therefore at least m+λm after δ↓0. Use λ=0 for β<1 and let λ↓log β from above when β≥1. This proves (1), including equality at the transition.

## Above and below the transition range

For any fixed δ>0, weighting by n^(−δ) gives

    T_j ≤ X^δ ∏_{p≤z} U_p(p^(−1/2−δ))^j.

When 0<δ<1/2 the product logarithm is O_δ(z^(1/2−δ)) by summing over all integers. For limsup log z/log L≤2 it is o(L) for every such δ, proving the subpower bound. For z=L^κ, κ>2, take δ>1/2−1/κ and then let it decrease to that endpoint.

For the converse with κ>2, (3) and u(p)≤2 provide at least N≫z/log z primes p in (z/2,z] with u(p)≥1. Take r=⌊L/log z⌋. The products of any r distinct such primes are ≤X with h_j(n)≥1. By unique factorization their contribution is ≥(N choose r) z^(−r/2)≥(N/r)^r z^(−r/2). Its logarithm is at least (1/2−1/κ+o(1))L. This proves (2). A subsequence with z≥L^κ and monotonicity in z settle the remaining necessity claim.

## Application to the parity flip

In [Parity.md](Parity.md) the quantity Σ_{n≤X}|B_z(n)|/√n lies between T₂(X,z) and T₂(X,z)H_v(√X). Taking v with all its primes gives H_v(√X)≪(1+L)^(5/3) by the same absolute series argument there, or directly H_v(√X)≪(1+L)^2 from v≤τ. Thus its logarithm has the identical main terms (1) and (2). The lower bound only concerns this absolute majorant. An upper bound for the periodic signed sum follows by multiplying the cost by c√X. Retaining gcd savings from the weight can only reduce that upper estimate.

## The second term above logarithmic square size

Let i=1 denote the signed channel and i=0 the mass channel, and write u_i for the corresponding absolute inverse. Let U_{ip} be its local polynomial. In particular u₁=u and u₀(p)=m(p). The proof above applied to M alone gives the prime mean for u₀ with constant d₀=1. For u₁ it gives d₁=2/3. Explicitly the residue 2 in the contour argument becomes 1, so Ψ_M(x)∼x, and the higher powers again cost O(√x log x).

Use T_{ij} for T_j with u_i in place of u. For z=C L^κ with C>0 fixed, κ>2 fixed, define

    σ₀ = 1−1/κ,       B = j d_i κ C^(1/κ).

The refinement of (2) is

    log T_{ij}(X,z) = (σ₀−1/2)L + (1+log B+o(1)) L/log z.           (5)

To prove it put σ=σ₀+λ/log z with λ any bounded real number and W=∏_{p≤z}U_{ip}(p^−σ)^j. Under these local probability weights the mean and variance of Y=log n and the logarithm of W satisfy

    E Y = (B exp(−λ)+o(1)) L,
    Var(Y) = O(L log z),
    log W = (B exp(−λ)+o(1)) L/log z.                              (6)

Indeed the quadratic tails are summable with any fixed powers of log p, since σ₀>1/2. Partial summation with the prime mean gives Σ_{p≤z}u_i(p)(log p)p^(−σ₀)∼d_i κ z^(1/κ) and the version omitting log p has the extra factor 1/log z. The relative contribution of p≤z^(1−η) tends to zero as before. This last argument is uniform on every compact interval of λ since exp(−λ log p/log z) is uniformly bounded and uniformly continuous in log p/log z there. The variance again follows from independent bounded valuations, using Σ_{p≤z}(log p)p^(−σ₀)≪z^(1/κ).

Take λ=log B for the upper bound T_{ij}≤W exp((σ−1/2)L). For the lower bound choose λ=λ_L so that E Y=L−L^(3/4). This is possible by continuity, using (6) at log B±1 to bracket the desired value. Formula (6) gives λ_L=log B+o(1). The probability of L−2L^(3/4)≤Y≤L tends to one by the variance bound. Restoring the weight exp((σ−1/2)Y) there costs only O(L^(3/4))=o(L/log z) in the logarithm relative to the endpoint. This proves (5). In particular, the sign of the secondary term changes at B=1/e. At equality (5) alone is inconclusive.

## An endpoint admissible in the actual coupled test

Use the exact definitions of the kernels, scales, labels, zero block and prime-power identities from [Long.md](../../ellipse30/Long.md). The following substitution uses its periodic lattice estimate, kernel bounds, mass integral zero and normalization. It does not require any estimate on the surviving even population.

For σ in (1/2,1) the nonnegative majorant in the proof of (2)–(4) there may be replaced in channel i by

    ℰ_i(σ,z) = ∏_{p≤z} U_{ip}(p^−σ)^2  ∏_{p>z}(1+p^−2σ)^2.

In fact the first small-prime series in that proof is bounded by u_i on the smooth integers even with arbitrary labels of modulus ≤1, and the second has local absolute series U_{ip}. The products dominate their convolution uniformly in the whole label. For p>z the two local factors have a product with coefficients at T² and T⁴ of modulus at most 2 and 1 respectively. The zero block has the same upper bound, with one fewer small factor and a large factor ≤1+p^−2σ. Keeping a common majorant for all residues permits the single periodic lattice estimate at each divisor. For the mass main term the full absolutely summable coefficient is retained, and its integral still vanishes. This gives exactly the same error O_W(M Z^σ ℰ_i(σ,z)), uniformly for σ in the indicated range.

Fix J≥1, m=b^J and m² b^98≤Z≤m² b^102 as in that test. This b is the scale. Let L=log Z and

    κ* = (2J+102)/(J+2),     z=C L^κ*,     0<C<(2eκ*)^(−κ*).

Then κ*>2 and σ₀=1−1/κ*=1/2+49/(2J+102). Set B₀=2κ* C^(1/κ*), λ=log B₀ and σ=σ₀+λ/log z, eventually strictly between 1/2 and 1. The large-prime product has bounded logarithm since σ is separated from 1/2. Formula (6) for j=2 gives

    Z^σ ℰ_i(σ,z) ≤ Z^σ₀ exp((1+log B₀+o(1)) L/log z).

The estimate is simultaneous since d₁≤d₀. By the strict condition on C the exponential factor tends to zero, while Z^σ₀≤√Z b^49 throughout the shell. Hence at M=1 both discarded rows have size o(√Z b^49) at the endpoint exponent κ*, with a sufficiently small fixed leading constant in z. In fact M≤exp(η L/log z) is allowed for every fixed η<−1−log B₀. Formula (5) shows the full positive mass majorant for the small part already exceeds the endpoint budget at the upper shell if C>(2eκ*)^(−κ*). That last comparison does not preclude a different method.

At z=L² choose σ=1/2+(log 4)/log z. The large-prime product now has logarithm O(log log z) by log ζ(2σ) and the elementary integral comparison. Formula (4) in the mass case uses β=4, and the signed case has smaller β. Hence the allowed periodic label range can be enlarged to

    M ≤ b^49 exp(−(1+log 4+η)L/log z)

for any fixed η>0 while preserving o(√Z b^49) errors. This contains M≤b^(49−ε) for every fixed ε>0 at sufficiently large b. The one-sided requirement on twice the surviving mass-minus-signed difference, with the revised threshold z throughout, remains a separate obligation.

