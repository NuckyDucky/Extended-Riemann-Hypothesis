# A finite dyadic recursion with no Laurent or integral inputs

**Written result.** The two-delay argument in [Polylog](Polylog.md) can use only point evaluations. It requires the form and inverse tables through \(O((\log Z)^{2q})\) for a fixed compact Gevrey-q bump, \(q>1\), and attains \(O((\log Z)^2)\) for a particular varying compact family. For that varying family there is a deterministic \(Z^{1/2+o(1)}\) bit-operation upper bound at integer Z for prescribed absolute precision \(Z^{-A}\), A fixed. This is an asymptotic construction with potentially large constants. It is not a measured runtime and is not an estimate on the size or sign of the prime discrepancy.

The new observation is to take a **second dyadic difference before the Mellin shift**. It kills the double pole and permits a common formula for both rows without any pole constants. Use the original \(a_i,\mu_i,\Lambda_i\) from [Long](../../ellipse30/Long.md). For \(x>0\) define
\[
 g_i(x)=x^{-1}\sum_n\Lambda_i(n)W(n/x),
 \qquad T_0(Z)-T_1(Z)=Z\big(g_0(Z)-g_1(Z)-1\big)
\]
at sufficiently large Z. Both functions are zero on \(x\le1\). In this note \(g_i\) has the actual scale x as argument, not its logarithm.

## Recipe

For either row suppress i. Use the final scale to set \(B=\lceil\log_2 Z\rceil\) and \(H=\lceil C B^{2q}\rceil\) for a sufficiently large fixed constant C depending on A and the derivative bounds. In the varying case below set \(q=1\). Take the switch \(\chi\) equal to 1 on \([0,1]\), zero on \([2,\infty)\), and between zero and one. For a fixed Gevrey bump use the log switch from Polylog. Put \(c_0=1,c_1=-2,c_2=1\). Use f as a trial input. For \(H<x\le Z\), set
\[
 \begin{split}
 \mathcal D_x(f)=
 \sum_{d,m<2H} \frac{\mu(d)a(m)}{dm}\sum_{j=0}^2 c_j
  \left[\chi(2^j dm/H)-
            \mathbf1_{d\le x/H}\chi(2^j m/H)\right]
                      f(x/(2^jdm)).
 \end{split}                                                       \tag{1}
\]
The **same** switch and threshold are used in both rows. The output \(\widetilde g\) is defined by
\[
 \begin{cases}
  \widetilde g(x)=g(x),&0<x\le H,\\
  \widetilde g(x)=2\widetilde g(x/2)-\widetilde g(x/4)
                    +\mathcal D_x(\widetilde g),&H<x\le Z .
 \end{cases}                                                       \tag{2}
\]
Omit terms with zero bracket before evaluating a child. For \(d\le x/H\) the bracket vanishes when \(2^jdm\le H\). Otherwise \(d>x/H\) already implies \(x/(2^jdm)<H\). Thus every nonzero term in (1) uses input only through \(\max(H,x/H)\). The simple dyadic terms in (2) descend strictly as well. All variable arithmetic inputs are below \(2H\). No later prime values are supplied at any step.

## Why the recipe works

Write \(J(y)=\sum_n\Lambda(n)W(ny)\), so \(g(x)=J(1/x)/x\). With \(v\ge1\), define
\[
 K_v(y)=\sum_{m\ge1} a(m)
       \sum_{j=0}^2 c_j 2^j\chi(2^jvmy)\, J(2^j my).
\]
It vanishes at \(y\ge2/v\). Its Mellin transform is
\[
 (1-2^{1-s})^2
 \left[-F'(s)\widehat W(s)-F(s)D_v(s)\right],
 \quad D_v(s)=\int_0^{\log v}(1-\chi(ve^{-t}))J(e^{-t})e^{-st}\,dt .
                                                                    \tag{3}
\]
Indeed the full uncropped transform of J is \(-F'/F\) times \(\widehat W\) initially on \(\Re s>1\). The removed part has the displayed compact transform. The inverse denominator cancels algebraically, the only possible pole is of order at most two at 1, and the dyadic difference removes it. No reciprocal of a field series is shifted.

For true input and \(x>H\), the convolution unit gives
\[
 x^{-1}\sum_d\mu(d)K_{x/H}(d/x)=g(x)-2g(x/2)+g(x/4).
\]
Only \(dm=1\) survives and all three switches there equal one for \(H\ge4\). Subtract \(x^{-1}\mu(d)K_{x/(Hd)}(d/x)\) only when \(d\le x/H\) and \(d<2H\). The remaining expression is precisely (1), upon converting J to g. This is a finite algebraic equality before estimating the subtractions.

For every prescribed fixed \(A>0\), the **sum of the absolute values of the subtractions** is \(O(Z^{-A-4})\) uniformly for \(H<x\le Z\), with C sufficiently large. Here are the analytic details. On \(\Re s=-B\), the degree-two completed functional equation gives
\[
 |F(s)|+|F'(s)|\ll C_0^B(1+|s|)^{2B+4}
\]
by the exact product of \(2B+1\) linear factors in [Polylog, (3)](Polylog.md). The factor \((1-2^{1-s})^2\) costs only \(O(4^B)\). For fixed Gevrey q, integrating the compact transforms \(\widehat W,D_v\) by parts \(2B+10\) times gives
\[
 |K_v(y)|\ll (1+\log v)^2 v(vy)^B
       \exp(2qB\log B+C_1B).
\]
The proof in Polylog uses only the derivative bounds and compact support in the log variable. Removing V improves the derivative estimate. The same proof works for finite differentiability through \(2B+10\), provided the extended functions have those continuous derivatives, with derivative bounds \(e^{O(B)}(C_2B)^j\) for \(0\le j\le2B+10\) in the case \(q=1\). On the horizontal segments one needs the analogous fixed-strip polynomial bounds of degree at most \(2B+4\). These follow by the strip maximum principle applied between \(-B\) and 2 after pole removal, using the bounds at \(-B\), absolute convergence at 2, and the split theta formula in [Principal](Principal.md). Alternatively one can first smooth the finite-order windows by a compact approximate identity with bounded derivatives up to the needed order, shift for each smooth window, and take the limit in the finite sums.

In every subtraction \(v=x/(Hd)\ge1,\ y=d/x\), hence \(vy=1/H\) exactly. Summing and normalizing gives
\[
 \ll (1+\log Z)^2 (1+\log(2H))^2
       \exp\big((C_1-\log C)B\big),
\]
using \(\sum_{d<2H}|\mu(d)|/d\ll(1+\log(2H))^2\). This proves the claimed local precision since \(B\ge\log_2 Z\).

## Stability of the second difference

A naive bound iterating the absolute coefficients 2 and 1 loses the cancellation of the dyadic difference. Instead group by the intervals \(H^l<x\le H^{l+1}\). In one such interval the discrepancy in (1) costs at most
\(C_3(1+\log H)^4\) times the maximum error in earlier intervals. This follows from \(|\mu|,|a|\le\tau\) and the support check. If
\(e(x)-2e(x/2)+e(x/4)=r(x)\), then
\[
 e(x)=(n+1)e(x/2^n)-n e(x/2^{n+1})
          +\sum_{j=0}^{n-1}(j+1)r(x/2^j).
\]
Use the least n leaving the current interval, so \(n\le1+\log_2 H\). Thus each interval amplifies the previous error and local forcing by at most \(C_4(1+\log H)^6\). Across \(O(1+\log Z/\log H)\) intervals the resulting cumulative amplification including summation is \(Z^{o(1)}\). It follows that \(\widetilde g(Z)-g(Z)=O(Z^{-A-3})\) in each row, and the reconstructed unnormalized difference has error \(O(Z^{-A})\).

## Number of distinct evaluations

Memoize by the integer n in \(x=Z/n\). Every newly evaluated child has \(n\) multiplied by \(2^jdm\), or by 2 or 4. All prime divisors are at most \(2H\). Return zero directly for \(n\ge Z\). The number of distinct nontrivial states is therefore bounded by
\[
 \Psi(Z,2H)
 \le Z^\sigma\prod_{p\le2H}(1-p^{-\sigma})^{-1}
 \le Z^\sigma\exp(O_q(H^{1-\sigma}/\log H))
 =Z^{1-1/(2q)+o(1)},\qquad \sigma=1-\frac1{2q}.
\]
The first inequality is Rankin's bound and the second uses Chebyshev and summation by parts. Each state costs only \((\log Z)^{O_q(1)}\) arithmetic operations and density or switch evaluations. An implementation can use a comparison tree with \(O(\log Z)\) lookup overhead and \(O(\log Z)\)-bit state keys for integral Z. A direct recursion can also use bounded stack depth since each nonzero edge at least doubles n. This count does not require allocating an array through Z. For a general fixed density, this is an operation count in a model with function evaluations. A bit bound needs a specified representation of the density.

## An explicit varying family for the endpoint

Choose positive rational \(a,w,l\) with \([a,a+w+l]\subset(e^{-c},1)\). For \(B=\lceil\log_2 Z\rceil,\ r=2B+14\), let
\[
 p_r(u)=\frac{(2r+1)!}{(r!)^2}u^r(1-u)^r\mathbf1_{[0,1]}(u).
\]
It is a probability density by the beta integral. For computation use
\[
 W_B(x)=\frac1w\int_a^{a+w}\frac1l p_r((x-y)/l)\,dy,\qquad
 \chi_B(x)=1-\int_{-\infty}^{x-1}p_r(y)\,dy.
\]
The support of \(W_B\) lies in the indicated interval, \(\int W_B=1,\ \|W_B\|_\infty\le1/w\), and \(\chi_B\) is a bounded switch. Both are rational piecewise polynomials, including at rational break points. Their zero or constant extensions are at least \(C^{2B+10}\). In log coordinates their derivatives of order \(j\le2B+10\) are bounded by \(e^{O(B)}(C_5 B)^j\). To check this, expand the polynomial pieces in x, whose absolute coefficient sums are bounded by \(e^{O(B)}\) by binomial expansion and the fixed rational affine changes. The degree is \(O(B)\) and \(x\partial_x\) multiplies each monomial by its degree. The relevant x are bounded by 2. This proves the endpoint derivative bound in (3). Smoothness of order \(2B+10\) is enough for the stated algorithmic estimate.

For a genuinely smooth family, fix a nonnegative smooth compact probability density on \((-1,1)\). Convolve \(W_B\) with its rescaling to radius \(e^{-B^2}\) in the x variable and denote the result by \(W_B^*\). For large B it is supported in \((e^{-c},1)\), has integral one and the same uniform supremum bound. The corresponding log density is \(\rho_B(t)=e^{-t} W_B^*(e^{-t})\). The sup-norm change is at most \(e^{-B^2+O(B)}\) by the first derivative bound in x. Thus the unnormalized true readings change by at most \(O(Z\log Z)e^{-B^2+O(B)}=O_A(Z^{-A})\), by \(|\Lambda_i(n)|\le2\log n\). Computing with the rational \(W_B\) therefore suffices for the stated precision on the smooth \(W_B^*\). This family is deliberately allowed to depend on the final scale. It can also be fixed across a whole comparable shell by taking the ceiling of the largest binary logarithm there.

## Bit complexity for integer Z and this varying family

Use \(q=1\), C a sufficiently large fixed integer and \(H=C B^2\). The constants in the estimates may depend on the chosen precision and rational support. All switch and weight arguments are rational at every visited state. The rational piecewise polynomials can be evaluated exactly at a cost polynomial in \(\log Z\) using the explicit antiderivative above. Their degrees are \(O(\log Z)\) and integer or rational coefficients have polynomial bit length. The form and inverse tables to \(2H\) can be obtained by direct form enumeration and finite Dirichlet recursion with polynomial bit cost at this height. The \(\Lambda_i(n)\) are fixed integer multiples of \(\log p\) at prime powers. For the required absolute precision in base values one can approximate these logarithms to \(O_A(\log Z)\) binary places with a fixed sufficiently large factor by reducing to \([1,2]\) and summing the atanh series of argument at most \(1/3\), with a geometric remainder bound.

Store each state rounded to \(C_6\lceil\log_2 Z\rceil\) fractional bits for fixed \(C_6>A+10\). Individual state sums can first be evaluated exactly as rationals given the rounded children. There are at most \(O(H^2)\) terms per state and the product of their denominators has polynomial bit length, since each denominator does. Integer parts have polynomial bit length as well, from the trivial true bound \(g(x)=O(1+\log x)\), the stability estimate and the bounded switch coefficients. The per-state rounding error and the base logarithm error, taken below \(Z^{-A-5}\), are covered by the same triangular summation and \(Z^{o(1)}\) amplification. Multiplication by Z at the end is harmless with this margin. This proves the theoretical bit-operation bound \(Z^{1/2+o(1)}\) for fixed A. No numerical claim at small working heights or optimality claim is intended.

## Checks and limitations

[VerifyFinite.py](VerifyFinite.py) checked [92 exact steps](FiniteResult.json) of the omitted-row identity with the original inverse and representation tables, rational switches and synthetic logarithms. The step residual is essential at small heights. In particular these finite identities do not assert small error on their own. [Experiment.py](Experiment.py) uses genuine logarithms with a fixed Gevrey-2 bump. At \(Z=131072,\ H=4096\), the [observed normalized absolute discrepancy](Experiment.json) was \(0.02216\), larger than the true reading's magnitude \(0.0002754\). The thresholds were empirical and well outside any explicit guarantee.

[Defect.py](Defect.py) independently evaluates the omitted rows by first collapsing \(a*\Lambda=a\log\), then correcting the terms in which the switch differs from 1. It agrees with the previous example within \(10^{-10}\). At \(Z=2097152\) the [normalized absolute residuals](Defect.json) were \(2.13\cdot10^{-6}\) at \(H=65536\) and \(8.97\cdot10^{-9}\) at \(H=262144\). These are binary64 diagnostics using full data through Z. See the [independent review](../concave/DelayReview.md) for a lower bound on the state count in the specified recursion and a warning about perturbations of arbitrary trial data.
