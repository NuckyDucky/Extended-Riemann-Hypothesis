# A multiplicatively sharp finite-prime saddle

**Written theorem.** This is a refinement of [Endpoint](Endpoint.md). The integral approximation in [Critical](Critical.md) resolves the logarithm of the positive cost to arbitrary fixed inverse-logarithmic order. By retaining the actual finite Euler product we can also recover the full factor in front of the exponential. This proof only requires the first-order prime mean in Endpoint.md, without any error term or estimate in short intervals.

Write L=log X, z=C L^κ with κ≥2 fixed and C varying in a compact subinterval of (0,∞). Let i=0 or 1 and j=1 or 2, and use the notation in Endpoint.md. Define

    W(σ) = ∏_{p≤z} U_{ip}(p^−σ)^j,
    μ(σ) = −(log W)′(σ),      s(σ)² = (log W)″(σ).

Take σ to be the unique real solution of μ(σ)=L. Set a=σ−1/2 and s=s(σ). Along any such sequence with a s→+∞ one has

    T_{ij}(X,z) ∼ X^a W(σ) / (a s √(2π)).                           (10)

This applies for all κ>2. For κ=2 it applies whenever 2j d_i√C stays above 1 by a fixed positive margin. The more general form allows a decreasing to zero subject to a s→+∞. With d_i=1 for mass and 2/3 for signed, the large-prime terms in the parity correction are treated separately below.

## The finite tilted distribution

Give n probability proportional to h_j(n)n^(−σ) over integers supported on primes ≤z, with h_j from channel i. The normalization is W(σ). The variable Y=log n is a sum of independent variables Y_p=v_p(n)log p in [0,4 log p]. Their total mean and variance are μ(σ) and s(σ)². Thus μ decreases strictly. With y=log z and σ₀=1−1/κ, the real-axis prime mean gives, uniformly on bounded λ intervals at σ=σ₀+λ/y,

    μ(σ) ∼ j d_i κ C^(1/κ) exp(−λ) L,     s(σ)² ∼ μ(σ) y.

Indeed the variance has linear terms j Σ u_i(p)(log p)² p^−σ, and higher terms total O(Σ_{n≤z}(log n)²/n)=O(y³), also when κ=2 and λ is bounded negative. The linear sum gains a factor asymptotic to y over the linear mean because primes ≤z^(1−η) contribute negligibly for each fixed η>0. The same argument for the mean is given in (4) and (6) of Endpoint.md. This proves existence of the solution for all large X and

    σ = σ₀+[log(j d_i κ C^(1/κ))+o(1)]/y,      s² ∼ L y.

Put Z=Y−L for this tilt and ψ(t)=E exp(itZ). We require two bounds and pointwise convergence.

1. At |t|≤1/(4y), compare two independent copies of each local variable. Since 1−cos v≥v²/4 for |v|≤1,

       |E exp(itY_p)|² ≤ 1−t² Var(Y_p)/2,     |ψ(t)| ≤ exp(−s² t²/4).

   For fixed r, ψ(r/s)→exp(−r²/2). Indeed expansion around each local mean gives the second term −r² Var(Y_p)/(2s²) and a summed absolute remainder O_r(y/s), since the centered variables are bounded by 4y. The maximum variance divided by s² tends to zero, so taking the product gives this limit.

2. For every fixed A>0, uniformly on 1/(4y)≤|t|≤A,

       |ψ(t)| ≤ exp(−c_A L/y⁷).                                      (11)

   In (z/2,z] at least c z/y primes have u_i(p)≥1 by the prime mean and u_i(p)≤2. Discard integers n for which dist(t log n,2πℤ)≤y^−3. The image of the interval has length at most A log 2, so O_A(1) neighborhoods occur. Each preimage has real length ≤2z y^−3/|t|≤8z/y² by differentiation. Thus O_A(z/y²+1) integers are discarded, a negligible fraction even among the eligible primes. At each remaining prime the probabilities of exponent 0 and 1 are respectively ≫1 and ≫p^−σ. In the independent-copy identity for the squared characteristic function these two outcomes alone give a loss ≫p^−σ y^−6 by the squared distance from multiples of 2π. Multiplying gives (11) since z^(1−σ)≍L. All other local factors have modulus ≤1. No prime counts in the discarded neighborhoods are assumed.

## Passing to a sharp cutoff

Let ν be the finite measure a s times the distribution of aZ. For every Schwartz function g whose Fourier transform ĝ(t)=∫g(x)e^(−itx)dx is smooth and compactly supported, Fourier inversion gives

    ∫g dν = (a s)/(2π) ∫ ĝ(t) ψ(at) dt → (1/√(2π))∫ g(x)dx.

On |at|≤1/(4y) substitute r=a s t and use the Gaussian bound and convergence in step 1, with a s→∞. The remaining compact frequency range contributes o(1) by (11), since a is bounded. The same estimates give an absolute upper bound independent of translation of g, since translating only multiplies ĝ by a complex phase.

For clarity this suffices to pass to the discontinuous test without assuming a density for the discrete law. Choose a nonnegative Schwartz kernel k with smooth compact Fourier support, integral 1, and k>0 on [−1,1]. One may square the modulus of the inverse Fourier transform of a smooth compact bump with positive integral, dilate and normalize. The translation bound then gives a uniform bound on ν of every unit interval. Every continuous compactly supported g can be approximated by g*k_H with k_H(x)=H k(Hx) as H→∞. These convolutions have smooth compact Fourier support because g has compact support. The errors tend to zero in the sum over all integer unit intervals of the sup norm on each interval, by uniform approximation on bounded intervals and rapid decay off the support. Thus the same convergence holds for g. Continuous upper and lower approximations at finitely many endpoints give it for e^x restricted to [−B,0] for any fixed B>0, since the limiting measure has no atoms. The omitted tail on x<−B is O(e^−B) uniformly by the unit-interval bound. Consequently

    a s E[e^(aZ) 1_{Z≤0}] → 1/√(2π).

Multiplying by X^a W(σ)/(a s) gives (10). The proof includes the case when X itself is a supported integer.

If instead μ(1/2)≤L+O(s(1/2)), one has

    T_{ij}(X,z)/W(1/2) = Φ((L−μ(1/2))/s(1/2)) + o(1),

where Φ is the standard normal distribution function. Indeed the same Taylor argument at 1/2 applies with mean and variance both tending to infinity and y/s(1/2)→0 by the prime mean. Fourier inversion for smooth compact tests and tightness by the variance bound give weak convergence, uniform on half-lines by monotonicity and continuity. Under the displayed condition the normal probability is bounded below by a positive constant, so this also provides a relative equivalent.

## Consequences for the original positive costs

For κ>2 and j=2 the absolute rational-flip correction has exactly the equivalent (10). At p>z the extra local factors at exponent σ are bounded by (1+p^−2σ)². Terms containing at least one such prime in the full tilted sum have relative weight O(z^(1−2σ)) by summing over all integers >z. A sharper argument avoids requiring this to be o(1/(a s)). For each fixed large part e the normalized smooth contribution is

    E[e^(a(Z+log e)) 1_{Z+log e≤0}] ≪ 1/(a s),

uniformly in e, by applying the unit-interval estimate above on a translated half-line. Thus the entire nonunit large part costs o(1) relative to (10), as z^(1−2σ)→0. This comparison is for unlabelled absolute coefficients. In a labelled upper bound the same estimate applies to the common majorant if the row error is evaluated only at divisors ≤X.

At the critical logarithmic scale the exact small positive cost, relative to X^(σ₀−1/2), therefore has logarithm

    (σ−σ₀)L + log W(σ) − log(a s √(2π)) + o(1).

This expression uses the actual finite prime data, without a replacement by a density integral. For the smoothed mass row the full main-term subtraction can also involve divisors larger than X. Using the untruncated upper product as in Critical.md remains valid independently of (10).

## Recovering the gain for the smoothed mass row

The full main-term subtraction just mentioned admits a sharper two-sided bound. For either channel choose the **mass** majorant B(e) whose local series are U_{0p}(T)² at p≤z and (1+T²)² at p>z. It dominates both signed and mass labelled convolution coefficients in Endpoint.md. It also dominates the zero block termwise. For a scale X define

    R(X) = Σ_{e≤X} B(e)√(X/e) + Σ_{e>X} B(e)X/e.

For κ>2 the actual smoothed errors in the parity transfer, including arbitrary allowed joint labels, are O_W(M R(X)). Here X is the outer scale Z of Long.md. To check this, for the unsmoothed prefix through x≤X, apply the periodic lattice estimate at x/e. At e≤x its error is O(M B(e)√(x/e)). For e>x the inner sum vanishes, so only the mass main term remains and is O(B(e)x/e). Consequently the prefix error is bounded by O(M R(x))≤O(M R(X)), since min(√t,t) is increasing in t. Integrating by parts against K_i(x/X) costs only the bounded integral of |K_i′|. The mass linear term vanishes because its kernel integrates to zero. The zero block has absolute value at most a constant times Σ_{e≤X} B(e)≤R(X). No conditional cancellation of the tail has been used.

Take the mass saddle j=2,i=0 above. Both a=σ−1/2 and b′=1−σ tend to strictly positive constants. The same local limit argument with s times the distribution of Z, without rescaling Z by a, gives

    R(X) ∼ [1/a + 1/b′] X^σ W(σ) / (s√(2π)).                        (12)

Indeed the normalized test is e^(aZ) on Z≤0 and e^(−b′ Z) on Z>0. Both tails are uniformly exponentially summable by the unit-interval bound. The limits of a and b′ justify replacing the fixed-integral constant by its displayed moving version. The large prime part again only shifts the test by log e, so the same uniform bound and the o(1) relative total weight for nonunit large parts justify (12).

For the coupled shell with κ=κ*, let L=log X and define

    D(z) = (σ−σ₀)L + log W(σ),

at the exact mass saddle for each cutoff z. Choose any diverging ω(L)=o(log L), and take z to be the **largest integer** in [C₀ L^κ/2, 2C₀ L^κ] for which

    D(z) ≤ ½ log(L log z) − ω(L).

The two ends bracket the threshold by (5) and the saddle approximation. Formula (12), s²∼L log z and X^σ₀≤√X b^49 then make all discarded errors o(√X b^49) at M=1. One may allow M=o(exp(ω(L))). If desired the threshold may be specified without an asymptotic inequality by taking ω(L)=log log L.

The chosen integer is close to exhausting this particular positive envelope. Indeed D is the minimum over real σ of (σ−σ₀)L+log W(σ) by strict convexity. Moving from z to z+1 can increase it by at most the newly added log factor evaluated at the previous minimizing σ, hence by o(1) uniformly in this range. The endpoint to the right fails the test, so maximality implies equality up to o(1). Conversely any sequence at the upper edge of the shell for which D(z)−½ log(L log z) is bounded below has R(X) bounded below by a fixed multiple of √X b^49 by (12). This is a statement about the explicit envelope only. The signed difference of retained rows remains unestimated.

## Finite diagnostics

The [numerical diagnostic](Saddle.py) enumerates every supported small-prime term below X in the mass case with j=2, z=⌊0.3(log X)³⌋, and gets the small-prime tail by subtracting its prefix from W(1). This tests the small factors alone, with floating-point square roots, logarithms and products. [Results](Saddle.json) for X=10⁴,10⁵,10⁶ give ratios of the exact small-side sum to (10) of 0.935, 0.968, 0.975, but the two-sided ratios to (12) are only 0.357, 0.464, 0.554. The latter asymptotic converges slowly when b′ s is small, as it is in this range.

A useful replacement for each 1/(w s √(2π)) at w=a or b′ is N(w s)=exp((w s)²/2)Φ(−w s), with Φ the standard normal distribution function. It has the same asymptotic by integrating the Gaussian tail, and is the weak normal limit of the corresponding one-sided tilted expectation if w s stays bounded and nonnegative. At these same cutoffs the two-sided ratios with this change are 0.937, 0.937, 0.937 to three decimals. The one-sided ratios become 1.063, 1.073, 1.063, so the replacement did not improve both diagnostics. None of these finite ratios certifies an asymptotic error bound.
