# A one-sided test on a single dyadic tent

**Conditional result.** Fix a number field $K$. A bound on one finite weighted sum for arbitrarily large integers $n$ implies the Riemann hypothesis for $\zeta_K$, positivity of every fresh Hankel matrix and the [finite-prime floor](PrimeComparison.md). The bound is the remaining arithmetic hypothesis. The proof allows different integers for different fields and different exponents.

## The arithmetic question

Let $d_K(p)$ count the degree-one prime ideals above the rational prime $p$. For $X>0$ put

$$
T(z)=\max(0,\min(z-1/2,1-z/2)),\qquad
P_B(X)=\frac{\log 2}{2}X-\sum_{p>B}d_K(p)\log p\ T(X/p).
$$

The sum is finite because the tent vanishes outside $[1/2,2]$. Write $[z]_+=\max(z,0)$. For every $\varepsilon>0$ and every natural $N$, the input asks for **one integer** $n\ge\max(2,N)$ with

$$
\sum_{k=n}^{n^2-1}\frac{[P_B(nk)]_+}{k\sqrt{nk}}\le n^\varepsilon.
$$

One fixed natural cutoff $B$ per field suffices. [The cutoff lemma](XiSigned.lean) proves that this grid sum agrees with the one for $B=0$ once $n^2\ge2B$. The test tolerates individual large deficits. It charges their weighted total.

The [signed identity](XiDyadic.lean) holds for arbitrary real coefficients $a_m$. For $a_p=d_K(p)\log p$ at primes $p>B$ and zero otherwise, define $S(y)=\sum_{1\le m\le y}a_m$ and $\Delta(y)=y/2-S(y)+S(y/2)$. Then

$$
P_B(X)=X\int_X^{2X}\Delta(y)\,\frac{dy}{y^2}.
$$

In particular, the sign is the sign of a **deficit**. Take the positive part after integration. Equivalently, for the same $n$ and every subset $A\subseteq\{n,\ldots,n^2-1\}$, require

$$
\sum_{k\in A}\frac{\sqrt{nk}}{k}
  \int_{nk}^{2nk}\Delta(y)\,\frac{dy}{y^2}\le n^\varepsilon.
$$

[XiTent.signed_iff](XiSigned.lean) follows by choosing all indices with nonnegative readings. A bound only for the complete set of indices would allow deficits and surpluses from different samples to cancel.

## How the results fit together

1. [CylinderPair](CylinderPair.lean) writes the tent as three ramps. [XiTent](XiTent.lean) applies the corresponding three shifts to the compensated field discrepancy. The linear centering term cancels. The all-prime-power deficit $Z_K(u)$ at $X=e^u$ subtracts every ideal-power tent with weight $\log N\mathfrak p$. [XiReduced](XiReduced.lean) injects the degree-one terms into that finite sum, so $Z_K(u)\le P_B(e^u)$.
2. [XiEndpoint](XiEndpoint.lean) uses $n^2\le nk<n^3$ to compare the critical sum to the sums with exponent $1/2<\theta<1$. [XiVariation](XiVariation.lean) controls the one-sided change between successive samples using $0\le a_m\le[K:\mathbb Q]\log m$. [XiGrid](XiGrid.lean) sums the interpolation error at a cost of $C\log n$ for fixed $\theta$. This gives arbitrarily late windows $[U,3U/2]$ with $\int_U^{3U/2}[Z_K(u)]_+e^{-\theta u}\,du\le e^{\eta U}$ for every $\eta>0$.
3. [XiArea](XiArea.lean) shifts the exponent slightly to bound that integral by one, then selects factorial moments and every fixed forward offset along one sequence. The moments keep their signs.
4. For $\Re s>3$, [the transform](XiTent.lean) is

$$
\int_0^\infty Z_K(u)e^{-su}\,du
=L(s)\frac{\zeta'_K}{\zeta_K}(s)+\frac{\log 2}{2(s-1)},\qquad
L(s)=\frac{(1-2^{-s})(1-2^{s-1})}{s(1-s)}.
$$

[XiKernel](XiKernel.lean) fills both removable points and gives $L(1)=\log(2)/2$. For $F(s)=(s-1)\zeta_K(s)$ the expression becomes $L(s)F'(s)/F(s)-(L(s)-L(1))/(s-1)$. A zero $\rho$ of multiplicity $m$ contributes $+mL(\rho)$. The multiplier has no zeros in the open strip and is positive on its real interval.

5. [XiWeighted](XiWeighted.lean) removes all nearest zeros with their weights. The finite phase argument in [XiWindow](XiWindow.lean) treats tied distances. [XiCriterion](XiCriterion.lean) combines these facts with the moment bounds. [XiEndpoint](XiEndpoint.lean) concludes the field theorem, the [matrix criterion](Spectrum.md) and the [unit floor](SquarePrimeBump.lean). The all-field theorem is conditional on the displayed arithmetic input for every field.

## Source and scope

Lin Xi, [*Finite Structures and Joint Estimates, From Common Origins to Prime Distribution*](https://doi.org/10.5281/zenodo.24836955), English PDF pp. 308–310, equations (6.37) through (7.6), motivated the use of arbitrarily late one-sided windows. The argument here uses the project's Dedekind zeta functions, degree-one counts and [cylinder windows](EarlierWindows.md). No arithmetic estimate from the preprint is assumed or certified. A Gemini review of the signed dyadic calculation prompted the direct integral test. The Lean proofs and the finite grid reduction are given here.

A single change of scale by eight is a positive combination of five translates of the dyadic difference. Iterating the dyadic difference three times on a ramp gives a sign-changing function. The exact distinction is checked by `jump_eight` and `repeated_difference` in [XiSigned](XiSigned.lean).

The [Lean 4.37 scope](../../../lean437/scopes/xi-window.json) now uses [XiBridge](XiBridge.lean) as its root and includes the [Green progression and persistence result](XiGreen.md). Its conclusions are implications. The code establishes neither the prime estimate nor the converse to the field implication.
