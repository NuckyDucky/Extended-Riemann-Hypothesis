# The prefactor and the height of a critical mark

This note combines [RealWindow](RealWindow.md) with the entropy expression in [HeightSupport](../../HeightSupport.md). It retains the multiplicative constant in the expected count of the truncated family. The probability statements concern the full family of directions. All hypotheses on \(n,r,s\) and the balanced independent ternary model are those of [RealWindow](RealWindow.md).

Let \(H\ge1\) be an integer or infinity, and allow it to vary with \(n,r\). Let \(A\) consist either of \(1,\ldots,H\) or of both signs of \(1,\ldots,H\), using every positive magnitude when \(H=\infty\). Write \(d_A=1\) or \(2\), respectively. Count directions of primitive integer marks with nonzero entries from \(A\). For the signed choice identify overall sign. For the positive choice count only the positive representative. These conventions make the finite-height counting insensitive to rescaling by a common divisor.

## The same transition for every such alphabet

In [RealWindow](RealWindow.md) replace the coefficient sum and the transition parameter by
\[
 A_{s,r}(A)=\sum_{v\in A^s}\|v\|^{-r},\qquad
 \Lambda_s(A)=\frac{n^{4s-2} A_{s,r}(A)}{d_A (s-1)!\,(\sigma n\sqrt{2\pi})^r}.
\]
Then the same threshold, relative concentration and Poisson transition hold. For the minimum over smaller supports, use the same cap on all sizes in the comparison. For a cap on actual integer marks, division by their common divisor stays in \(A\), so the minimum over these directions is the minimum for the original cap. For arbitrary positive real directions at infinite height, the rational approximation argument still works because the strict positivity restriction is open on the specified coordinates.

Here are the uniformity details. In the Mellin integral use \(Z_A(t)=\sum_{j\in A} e^{-t j^2}\). The lower bound \(e^{-t}\) and the previous infinite-alphabet upper bound apply to every cap. Thus the same compact truncation with an exponentially small tail applies uniformly, with \(\log 2-2\) replaced by \(-2\) as the common lower bound for the exponent on \([1,2]\). The conditional discrete Gaussians on \(A\) have uniformly positive mass at magnitude one and uniformly bounded exponential moments of the squares on this compact interval. These were the only distributional inputs for coefficient estimates (8) and (10) of [RealWindow](RealWindow.md). Sign normalization changes just the factor \(d_A\). The independent and dependent tuple estimates in Section 6 use only primitivity and the properties in (8). Neither requires the full alphabet to be present. This proves the extension.

## A unique maximizing parameter

Put \(\kappa=r/(2s)\) and \(F_A(t)=\kappa\log t+\log Z_A(t)\). We work throughout \(0.12\le s/r\le0.52\), so \(25/26\le\kappa\le25/6\). Let \(\mu_A(t)\) and \(v_A(t)\) be the mean and variance of \(J^2\) when \(\Pr(J=j)=e^{-t j^2}/Z_A(t)\). Then \(\mu_A'(t)=-v_A(t)\). The maximum of \(F_A\) is unique and occurs at \(t_A\in[0.7,\kappa]\), characterized by
\[
 t_A\mu_A(t_A)=\kappa,\qquad
 -t_A^2 F_A''(t_A)=\kappa-t_A^2 v_A(t_A)>0 .
\]

First, for \(0<t\le0.7\), truncation at any cap can only decrease the mean of the squares. For the unrestricted alphabet write
\[
 \Theta(t)=\sum_{j\in\mathbb Z}e^{-t j^2}
 =\sqrt{\pi/t}\sum_{k\in\mathbb Z}e^{-\pi^2 k^2/t}.
\]
This follows by expanding the periodic sum \(\sum_j e^{-t(x+j)^2}\) in a Fourier series and evaluating at zero. Its coefficients are the Gaussian integrals \(\sqrt{\pi/t}\,e^{-\pi^2 k^2/t}\), obtained by integration by parts in the derivative with respect to the frequency and evaluation at frequency zero. The series converge absolutely with all needed derivatives on compact positive intervals of \(t\). Since the second sum in the formula for \(\Theta\) is increasing,
\[
 t\mu_A(t)\le\frac{-t\Theta'(t)}{\Theta(t)-1}
 \le \frac1{2(1-\sqrt{t/\pi})}<25/26
 \qquad(0<t\le0.7).
\]

For \(t\ge0.7\), with \(d_j=j^2-1\), use
\[
 t v_A(t)\le \sum_{j\ge2} t d_j^2 e^{-t d_j}<0.96 .
\]
Indeed each term decreases on this interval. At \(t=0.7\) the terms \(j=2,3,4\) are bounded respectively by \(0.773,0.167,0.0044\). The ratio between successive terms for \(j\ge4\) is at most \(3 e^{-6.3}<0.006\). The resulting sum is below \(0.96\). These decimal inequalities can also be obtained by bounding each exponential from below in the denominator by its Taylor sum through degree 24. Hence
\((t\mu_A(t))'=\mu_A(t)-t v_A(t)>0.04\).
Since \(\mu_A(t)\ge1\), this proves the assertions and bounds the curvature uniformly away from zero.

## The multiplicative constant

Let \(\Phi_A\) be as in [HeightSupport](../../HeightSupport.md), so
\[
 (\log 2)\Phi_A(2\kappa)=F_A(t_A)+\kappa-\kappa\log\kappa.
\]
Define
\[
 C_A=\left(1-\frac{t_A^2v_A(t_A)}{\kappa}\right)^{-1/2},\quad
 G_A(s)=s(4w-\log_2 s+\log_2 e+\Phi_A(r/s))-2w
       -r\log_2(\sigma n\sqrt{2\pi s}).
\]
Then uniformly in the stated ranges,
\[
 A_{s,r}(A)=(1+o(1))\,s^{-r/2}2^{s\Phi_A(r/s)} C_A ,
 \qquad
 \boxed{\displaystyle\Lambda_s(A)=(1+o(1))\,
 \frac{C_A}{d_A}\sqrt{\frac{s}{2\pi}}\, 2^{G_A(s)}.}
 \tag{1}
\]
In particular, if \(G_A(s)+\tfrac12\log_2(s/(2\pi))+\log_2(C_A/d_A)\to x\) for finite real \(x\), the limiting probability that the minimum support is \(s\) equals \(1-\exp(-2^x)\).

For the calculation, the compact truncation above reduces the integral
\(\int_0^\infty e^{s F_A(t)}dt/t\) to a common compact interval. All first three derivatives there are bounded uniformly by the exponential convergence of the defining series and \(Z_A(t)\ge e^{-t}\). For \(t\ge0.7\) in that interval,
\(F_A'(t)=(\kappa-t\mu_A(t))/t\) and the derivative bound just proved give
\(F_A(t)\le F_A(t_A)-c(t-t_A)^2\) for a uniform \(c>0\). Below \(0.7\) the exponent increases, and the gap between \(\kappa\) and \(0.7\mu_A(0.7)\) proved above keeps \(t_A\) a uniform positive distance above \(0.7\). Therefore the part outside \(|t-t_A|\le s^{-2/5}\) is exponentially small in a positive power of \(s\) relative to the maximum. On that shrinking neighborhood the cubic remainder times \(s\) is \(O(s^{-1/5})\). Integrating the quadratic approximation gives
\[
 (1+o(1))\,\frac{e^{sF_A(t_A)}}{t_A}
 \sqrt{\frac{2\pi}{s(-F_A''(t_A))}} .
\]
Divide by \(\Gamma(\kappa s)\) using Stirling's formula. This gives the first formula of (1), and applying Stirling again to \((s-1)!\) gives the second. When \(A=\{-1,1\}\) or \(A=\{1\}\), \(t_A=\kappa,\ v_A=0\), and the coefficient sum is exactly \(d_A^s s^{-r/2}\).

## Target coefficient and height distribution

The exact direction count also retains information on the individual coefficients. First, among the critical successes for any of these alphabets, restrict to the marks whose unique signal has magnitude one. The transition weight is multiplied by
\[
 q_A=\Pr_{\pi_{t_A}}\{|J|=1\}=\frac{d_A e^{-t_A}}{Z_A(t_A)} .
\]
More precisely, at bounded positive \(\Lambda_s(A)\) the count of this subclass and the complementary count have independent Poisson limits along subsequences on which their respective means converge, with means asymptotic to \(q_A\Lambda_s(A)\) and \((1-q_A)\Lambda_s(A)\) when the corresponding fractions stay positive. A fraction tending to zero has count tending to zero in probability. This follows because the conditional coefficient law in (5) of [RealWindow](RealWindow.md) is a mixture of independent entries, and its mixing parameter is within \(s^{-2/5}\) of \(t_A\) with probability tending to one. The sign normalization makes a unit signal equal to \(+1\).

Second, take \(A\) to be all nonzero integers and write \(t_\infty=t_A\). For any integer cap \(H\ge1\), put
\[
 p_H(t)=\Pr_{\pi_t}(|J|>H).
\]
If \(s p_H(t_\infty)\to z\in[0,\infty]\), the limiting fraction in coefficient weight whose height is at most \(H\) is \(e^{-z}\), with the value zero for \(z=\infty\). Indeed the ratio of the two sums \(A_{s,r}(\{\pm1,\ldots,\pm H\})/A_{s,r}(A)\) is the mixture average of \((1-p_H(t))^s\). For \(H=O(\sqrt{\log s})\), \(|\partial_t \log p_H(t)|\le C(1+H^2)\) on the relevant compact interval by comparison of the tail to its first summand. Thus the relative change in \(p_H\) on \(|t-t_\infty|\le s^{-2/5}\) is \(o(1)\). For \(H\) above a large fixed multiple of \(\sqrt{\log s}\), the entire compact interval gives \(sp_H(t)=o(1)\). This proves the claim, also for moving caps.

In particular the height of a critical primitive direction concentrates at the relative scale
\[
 \sqrt{\log s/t_\infty}.
\]
Here the assertion at a bounded positive critical parameter means that, conditional on any success of that size, all successful primitive directions of that size have height within any fixed positive relative tolerance with probability tending to one. Indeed \(p_H(t_\infty)\) is within fixed positive factors of \(e^{-t_\infty(H+1)^2}\), giving the two respective limits zero and one for the retained fractions at lower and upper cutoffs. This statement concerns the **exact critical size**. It is compatible with a small fixed height capturing nearly the entire support saving at order \(r/w\).

For clarity, the same Poisson splitting argument proves the claims for the signal and the height cutoffs. At a bounded positive critical parameter count only the finite family \(\mathcal F\) in Section 5 of [RealWindow](RealWindow.md), which omits no successes with probability tending to one. Color its members by any fixed finite partition of the coefficient conditions above. Take a mixed factorial moment of total degree \(k\). In the weighted independent sampling representation in Section 6 of that note, require the prescribed color at each draw. On disjoint supports the normalized probability is \(1+o(1)\) uniformly. The probability of a tuple with any support overlap is \(O_k(n^{-2})\), so the disjoint contribution after dividing by \(W_s^k\) is the product of the individual color fractions plus \(o(1)\). All overlapping and dependent contributions are bounded by the corresponding unrestricted estimates, which tend to zero in this normalization. The mixed factorial moments therefore converge to those of independent Poisson variables whenever the color fractions and total parameter converge. This also proves relative concentration for a positive fraction in the diverging regime, by the first two moments.

One may avoid all probabilistic references to the discarded event by formulating the moment statements only for this finite family. Statements on the full set of directions are distributional limits. In particular a nontrivial countable or continuous family on a rare singular list never enters the moment computation.
