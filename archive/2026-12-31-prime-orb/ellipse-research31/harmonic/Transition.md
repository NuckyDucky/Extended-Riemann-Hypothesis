# The parity prefix and the transition near the mode

Written independent review and extension of [Population](../obstruction/Population.md), with its notation \(L=\log Z,\ z=L^2,\ B=\prod_{p\le z} P_{0p}(1/p),\ R=3\pi/\sqrt{23},\ \lambda=\log(RBL),\ M=RB^2 Z/L,\ \pi_\lambda(k)=e^{-\lambda}\lambda^k/k!\). The full corrected kernel is essential. Here \(C_k\) is the mass minus signed population using exactly the rational-prime exponent-one label and the stated cutoff. Let \(\gamma\) be Euler's constant and \(\kappa=\Phi_0'(1)<0\).

## Result

For **every fixed** \(A>0\), uniformly in integers \(1\le r\le A\lambda\), put \(t=r/\lambda\). Then
\[
 \boxed{\displaystyle
 \sum_{\substack{1\le k\le r\\k\equiv r\ (2)}}(-1)^k C_k
 =-\kappa M\,\pi_\lambda(r)
 \frac{1+O_A(1/\lambda)}{(1+t)\Gamma(t)}.}
 \tag{1}
\]
In particular every nonempty even prefix up to any fixed multiple of the mode is eventually positive and exceeds the required power scale. Its complementary even tail has the opposite asymptotic, since the entire even sum excluding zero is \(O(Z e^{-c\sqrt L})\). This includes prefixes ending in the transition region. There is no vanishing factor \(t-1\) in (1). At fixed \(r/\lambda\to a>0\) the size is \(Z/L^{1+I(a)+o(1)}\) where \(I(a)=a\log a-a+1\). For the uniform comparison over \(r\le A\lambda\) the factor \(\pi_\lambda(r)\) is at least \(e^{-O_A(\lambda)}\) by \(r!\le r^r\), and \(1/\Gamma(t)\gg_A t\ge1/\lambda\). Thus \(Z/L^{O_A(1)}\) is a uniform lower bound. The original shell has a fixed positive power gap for each fixed J. This rules out a separate upper bound at receiver precision for **any** such prefix.

For the individual populations define
\[
 r_*=\lambda+\gamma+\frac{\zeta(2)-\zeta(3)}{\lambda}.
\]
There is a constant \(D_A>0\) such that for \(1\le k\le A\lambda\) and \(|k-r_*|>D_A/\lambda^2\),
\[
 \operatorname{sgn}((-1)^k C_k)=\operatorname{sgn}(r_*-k).
 \tag{2}
\]
The convention for \(\lambda\) uses the **finite** Euler product. Replacing it by a first-order approximation need not preserve this positional precision. No claim is made at a possible exceptional integer within the indicated distance.

## A compact-parameter contour without the radius restriction

The Mellin argument of Population (2) extends to **each fixed** \(A'>0\), with constants depending on \(A'\):
\[
 G(x)=\sum_{k\ge0}(-1)^k C_k x^k
 =\kappa M e^{\lambda(x-1)}H(x)+E(x),\quad H(x)=\frac{x-1}{\Gamma(x)},
 \quad |E(x)|\ll_{A'}Z L^{\Re x-3}(\log L)^{C_{A'}}+Ze^{-c_{A'}\sqrt L}
 \tag{3}
\]
for \(|x|\le A'\). At \(x=0,\pm1\) the error is exponentially small. To see the extension, the finite prime powers at the small primes and their analytic logarithms admit precisely the same polynomial-in-\(\log z\) bounds on a fixed parameter disk. The products at \(p>z\) still start quadratically, with a constant depending only on the disk. On the original line the Euler logarithm costs \(O(\log L)\), and the series with absolute weighted coefficients has at most polynomial growth in L by the local factors. Throughout the strip there is at most polynomial growth in height (with degree depending on the disk) away from the pole region, where one has powers of \(|s-1|^{-1}\). The rapidly decreasing transform permits the corresponding fixed number of integrations by parts. Restoring the omitted small norms still costs less than every negative power since \((A')^{k_z(d)}\) is bounded by a fixed power of d.

At the slit take the inner circle \(|w|=1/L\), \(w=s-1\), **without** shrinking it to zero. The leading jump plus this circle gives the usual reciprocal gamma term: rescale by \(y=Lw\), extend the lips to negative infinity at exponentially small cost, and first identify the integral of \(y^{1-x}e^y/(2\pi i)\) for \(\Re x<2\) by shrinking the unit circle and applying the gamma reflection formula. The rescaled contour with fixed unit circle defines an entire function of x by uniform integrability on compact sets. Hence it equals \(1/\Gamma(x-1)\) everywhere by analytic continuation. For the local error the circle length times the bound on \(|w|^{2-\Re x}\) is \(O_{A'}(L^{\Re x-3})\). The lips have the same bound by \(\int_1^\infty e^{-v} v^{2-\Re x}\,dv\ll_{A'}1\). This proves (3); no large-radius passage with constants uniform in \(A'\) is asserted.

## Extracting coefficients uniformly

For any fixed entire f with coefficients \(f_j\) and \(t=k/\lambda\le A,\ k\ge1\),
\[
 \frac{[x^k]e^{\lambda(x-1)}f(x)}{\pi_\lambda(k)}
 =\sum_{j\ge0} f_j\frac{k^{\underline j}}{\lambda^j}
 = f(t)+O_{A,f}(t/\lambda).
 \tag{4}
\]
Use the falling factorial with value zero for \(j>k\). The relative difference \(1-k^{\underline j}/k^j\) is bounded by \(\binom j2/k\) by counting collisions in j draws, including \(j>k\). Thus the difference in (4) costs at most \(t^2/k\sum_{j\ge2}|f_j|\binom j2 A^{j-2}\), as claimed.

The coefficients of E divided by \(M\pi_\lambda(k)\) are \(O_{A,N}(\lambda^{-N})\) for every fixed N. By Cauchy at radius \(t=k/\lambda\) and Stirling's upper bound, \(t^{-k}/\pi_\lambda(k)\ll\sqrt{k}\,e^{\lambda-k}\). Using \(e^\lambda=RBL,\ B\asymp1/\log L\), the first term in (3) for E costs after normalization at most \(O_A(L^{-1}(\log L)^{C'_A})\). The exponential term is even smaller. This bound also holds for the coefficients of \(E(x)/(1-x^2)\): take the same radius if \(|t-1|\ge1/\lambda\). Otherwise take \(1+2/\lambda\), which costs a bounded factor in the preceding comparison and changes \(L^{\Re x}\) at worst by \(e^{O(1)}\). The denominator costs \(O(\lambda)\) on either circle. For radii above one include the residues at \(1,-1\), each \(O(Ze^{-c\sqrt L})\) since the main term vanishes there. The same reasoning tolerates subtracting the constant \(C_0\) from G, where here the subscript 0 denotes the zero population.

Now
\[
 \frac{H(x)}{1-x^2}=-\frac1{(1+x)\Gamma(x)}
\]
is **entire**, including \(x=-1\). The left side of (1) is the coefficient of \(x^r\) in \((G(x)-G(0))/(1-x^2)\). Apply (4) to the entire multiplier on the right. Its magnitude on \(0<t\le A\) is \(\gg_A t\) since \(1/\Gamma(t)=t/\Gamma(1+t)\), proving the relative error in (1).


## Locating the switch

Equation (4) with \(f=H\) gives a normalized main term \(H(t)+O_A(t/\lambda)\). Since \(H(t)=t(t-1)/\Gamma(1+t)\), the sign after multiplication by \(\kappa<0\) agrees with (2) outside \(|k-\lambda|\le C_A\) for a sufficiently large fixed \(C_A\). Put \(d=k-\lambda\) in this bounded range.

Define the Charlier polynomials in the form
\[
 P_j=\lambda^j\frac{[x^k]e^{\lambda(x-1)}(x-1)^j}{\pi_\lambda(k)}.
\]
Their exponential generating function in j is \(e^{-\lambda y}(1+y)^k\), by expanding \(e^{\lambda y(x-1)}\) before extracting coefficients. Differentiation gives \(P_0=1,\ P_1=d,\ P_{j+1}=(d-j)P_j-j\lambda P_{j-1}\). In particular
\[
 P_2=d^2-d-\lambda,\quad P_3=d(d-1)(d-2)+(2-3d)\lambda,\quad
 P_4=3\lambda^2+O_A(\lambda),\quad P_5=O_A(\lambda^2).
\]

Expand \(H(1+y)=y+\gamma y^2+c_2 y^3+c_3 y^4+c_4 y^5+O(y^6)\) with
\(c_2=(\gamma^2-\zeta(2))/2,\ c_3=(\gamma^3-3\gamma\zeta(2)+2\zeta(3))/6\).
These coefficients follow from the Euler limit used in [MomentSign](MomentSign.md) by taking the logarithm. The remainder on the unit x-circle is bounded by a constant times \(|x-1|^6\) since H is entire. The absolute coefficient error after multiplying by the Poisson exponential is
\[
 O\left(\int_{-\pi}^\pi |v|^6 e^{-\lambda(1-\cos v)}dv\right)=O(\lambda^{-7/2})
\]
by \(1-\cos v\ge2v^2/\pi^2\). In this bounded d range \(\pi_\lambda(k)\asymp_A\lambda^{-1/2}\) by Stirling. Therefore
\[
 \frac{(-1)^k C_k}{\kappa M\pi_\lambda(k)}
 =\frac{d-\gamma}{\lambda}
   +\frac{Q(d)}{\lambda^2}+O_A(\lambda^{-3}),\qquad
 Q(d)=\gamma(d^2-d)+c_2(2-3d)+3c_3.
\]
The cancellation \(Q(\gamma)=\zeta(3)-\zeta(2)\) is exact by substitution. The derivative of \(d-\gamma+Q(d)/\lambda\) is \(1+O_A(1/\lambda)\) in this bounded interval. Its value at \(d_*=\gamma+(\zeta(2)-\zeta(3))/\lambda\) is \(O(\lambda^{-2})\). This proves (2), including the sign reversal contributed by \(\kappa\).

## Independent checks of Population

* Direct form counts through 31 give \(S(31)=0,\ H_a(31)=1072618057/2903050800>2/\sqrt{31}\), so the asserted lower estimate for \(F_1(1)\) follows by partial summation. The logarithmic derivative of \(F_0 F_1^2\) with a minus sign has nonnegative coefficients, including the ramified coefficient 3 at 23. The strip argument also admits separate proofs for \(F_0\) by trigonometric positivity and \(F_1\) by [Strip §§1–2](Strip.md).
* The small-prime product uses \(P^{1+x}\) and the large-prime ratio uses \(P^x\) because the generating weight at a single prime is **minus x**. At \(x=1\) the leading cut disappears by the zero of the kernel; at \(x=-1\) it disappears by the inverse factor. The orientation at \(x=0\) agrees with \(1/\Gamma(x-1)=-x+O(x^2)\). The omitted Euler tail in the Mertens product is \(O(z^{-1/2})\) by splitting at \(\sqrt z\).
* For the total variation estimate at radius 3/2, the error coefficient sum is \(O(ZL^{-3/2}(\log L)^C)\), negligible compared with \(M/\lambda^N\) for every fixed N. The coefficient ratio for the quadratic Poisson difference is \(((k-\lambda)^2-k)/\lambda^2\); its absolute expectation is bounded by \(2/\lambda\). The entire multiplier after removing the linear Taylor term has summable coefficients. Conditional on either parity, the centered characteristic function converges to the same Gaussian one, and second moments are bounded after conditioning since parity probabilities tend to one half. This justifies the four sign-parity shares. Equation (1) additionally fixes the sign of the partial sum through the switching region.
* [StripCheck.py](StripCheck.py) checks the rational inequalities of MomentSign and the local series ratios for the four classes and five rational deformations through degree 32. [Output](StripCheck.json) records these finite checks. They do not verify the analytic contour or asymptotic estimates by computation.

This is written mathematics. Nothing above gives an estimate at the required power precision for the complete coupled test.
