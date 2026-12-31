# A log-squared input height by iterating the two delays

**Written theorem.** Let \(T=T_0-T_1\) be the original coupled smooth reading in [Long](../../ellipse30/Long.md). Fix \(A>0\) and \(q>1\). For any fixed density \(\rho\) of Gevrey order q compactly supported in \((0,c)\), there is an explicit recursion with
\[
  T(Z)=\mathcal T(Z)+O_{A,\rho,q}(Z^{-A})
\]
using the form, inverse and prime-power tables only through
\[
                      C_{A,\rho,q}(\log Z)^{2q}.                   \tag{1}
\]
Thus every fixed exponent strictly above two is possible with a suitably chosen fixed bump. The same result holds at **exponent two** for a family of compactly supported smooth probability densities depending on the final scale Z, specified below. The density is held fixed throughout each recursion. This varying-bump variant does not assert the endpoint for an arbitrary fixed smooth density.

The recursion is finite, with \(O(\log Z/\log\log Z)\) steps along any branch, continuous integrals over shorter-scale data, and one fixed Laurent constant. The table height is not a bound on the number of operations. It does not yield a cancellation estimate by itself. This approach uses the two original inverses separately before taking the joint difference. The squarefree principal exterior from [Balanced](Balanced.md) is a different benefit.

## Real-variable notation

Write \(T_*=\log Z\), keeping the letter t for a smaller log scale. Take \(W(x)=\rho(-\log x)/x\) and \(V(x)=x^{-1}\int_x^\infty W\). For either row put \(a=a_i,\ \mu=\mu_i,\ F=F_i,\ \lambda=\Lambda_i,\ \delta=[i=0]\), and
\[
 f(t)=\sum_n\lambda(n)W(ne^{-t})-\delta V(e^{-t}).
\]
This vanishes at \(t\le0\) and is \(T_i(e^t)\) for \(t>c\). Its bilateral transform on \(\Re s>1\) is
\[
 \mathcal F(s)=\widehat W(s)\big(-F'(s)/F(s)-\delta/(s-1)\big).
\]
If \(\delta=1\), \(\mathcal F(1)=-C_0/R\) by the Laurent expansion in Long and \(\widehat W(1)=1\). The signed row will not need that constant.

Choose a smooth switch \(\chi\) on the positive axis, between zero and one, equal to 1 on \(x\le1\) and zero for \(x\ge2\), with \(\chi(e^{-u})\) of the same derivative class as the density. For \(v\ge1/2\) set
\[
 D_v(s;f)=\int_0^{\max(0,\log v)}
                  (1-\chi(ve^{-u})) f(u)e^{-su}\,du,\qquad
 b_v(f)=
 \begin{cases}
  -C_0/R-D_v(1;f)&i=0,\\
  0&i=1.
 \end{cases}
\]
For trial input g use the same expressions with f inside the finite integral replaced by g. Define
\[
 K_v(x;g)=\sum_m a(m)
   \left[\chi(vmx)\,g(-\log(mx))-v b_v(g) W(vmx)\right].
\]
These are finite sums, zero for \(x\ge2/v\). At true input the complete Mellin transform is
\[
 F(s)\big(\mathcal F(s)-D_v(s;f)-v^{1-s} b_v(f)\widehat W(s)\big).    \tag{2}
\]
It is entire. Multiplying out \(F\mathcal F\) cancels the logarithmic denominator. In the mass row the remaining pole of F at 1 is canceled by the choice of \(b_v\), since \(\widehat W(1)=1\). In the signed row \(F\mathcal F=-F'\widehat W\) is already entire. These are the only cancellations required.

## Uniform negative-line estimate

For integer \(B\ge2\) one has
\[
 |K_v(x;f)|\ \le\
 C(1+\log(2v))^{C_1}\,v(vx)^B
        \exp(2q B\log B+C_2 B).                                   \tag{3}
\]
The constants are independent of \(v,B,x,T_*\) in the fixed Gevrey setting. In the varying-bump case use \(q=1\) and the bound at the specific \(B=\lceil T_*\rceil\) used below, with constants uniform in the final scale. The exact coefficient \(2q\) in the logarithm is useful here.

To prove (3), the normalized self-duality of the two binary forms gives the same completed equation for both rows,
\[
 b^{-s}\Gamma(s)F(s)=b^{s-1}\Gamma(1-s)F(1-s),
 \qquad b=2\pi/\sqrt{23}.
\]
This follows by Poisson and the determinant-one quarter-turn as in [Bootstrap](Bootstrap.md). At \(s=-B+i\tau\), put \(w=s+B\). The gamma quotient is
\[
 \frac{\Gamma(1-s)}{\Gamma(s)}
 =\frac{\Gamma(1-w)}{\Gamma(1+w)}
    \prod_{j=1}^B(j-w)\prod_{j=0}^B(w-j).
\]
The first ratio has modulus one. Its derivative has modulus \(O(\log(2+|\tau|))\), for instance from the logarithmic derivative series for gamma at \(1\pm i\tau\) split at \(1+|\tau|\). The remaining product and its derivative are bounded by \((2B+2)(B+1+|\tau|)^{2B+1}\). The series \(F(1-s),F'(1-s)\) are uniformly bounded by absolute convergence. Consequently
\[
 |F(s)|+|F'(s)|\le C^B (1+|s|)^{2B+4}.
\]
There is no loss at \(\tau=0\) since the product formula is differentiated without dividing by its zero.

For the fixed density take derivative bounds \(C^{j+1}(j!)^q\) for \(\rho\) and the log switch. The same bounds hold up to a fixed exponential factor in j for products by the binomial rule. On \(u\ge0\) the derivatives of f of order j are bounded by
\[
 C^{j+1}(j!)^q (1+u)e^u .
\]
Indeed \(W(ne^{-u})=e^u \rho(u-\log n)/n\), with \(e^{u-c}\le n\le e^u\), \(|\lambda(n)|\le2\log n\), and \(V(e^{-u})=e^u\int_0^u\rho(r)\,dr\). The bounds for the varying family at \(0\le j\le2B+10\) are \(C^{j+1}(B+1)^j(1+u)e^u\) instead.

Integrate by parts \(j=2B+10\) times, using **s itself** in the denominator of the exponential transform. The compact log functions and all needed derivatives vanish at their endpoints. Thus on \(\Re s=-B\)
\[
 |D_v(s;f)|\ll v^{1+B}(1+\log(2v))^2 |s|^{-j} C^{j+1}(j!)^q,
 \qquad
 |\widehat W(s)|\ll e^{cB}|s|^{-j} C^{j+1}(j!)^q,
\]
with \((j!)^q\) replaced by \((B+1)^j\) in the varying case. If \(v<1\), \(D_v=0\); factors \(v^{-1-B}\le 2^{1+B}\) in the bound for the fixed full transform can be absorbed in \(C^B\). Also \(b_v\ll(1+\log(2v))^2\). The polynomial factors in \(|s|\) are now integrable with uniform room. For each fixed B the Mellin shift from 2 to \(-B\) is allowed by the fixed-strip bounds and rapid decay. Integrating (2) on that line proves (3), using \(j=2B+O(1)\). The degree is two here because **only one** F factor is used in each row.

## Two delays and a fixed logarithmic step

Choose \(B=\lceil T_*\rceil,\ h=2q\log B+C_3\), and fix these throughout the recursion. The positive constant \(C_3\) will be chosen sufficiently large depending on A and the fixed derivative bounds. For \(h<t\le T_*\), put \(X=e^t,\ Y=e^{t-h}\) and
\[
 \mathcal A(t;g)=
  \sum_{d<2e^h}\mu(d)\big(K_Y(d/X;g)-\mathbf1_{d\le Y}K_{Y/d}(d/X;g)\big).           \tag{4}
\]
All delays are at least \(1/2\). The first complete sum at true input equals \(f(t)\) exactly, since the convolution unit leaves \(\chi(Y/X)f(t)=f(t)\) and \(W(Y/X)=0\) for \(h>c\). In the second sum \(vx=e^{-h}\). By (3),
\[
 e^{-t}|f(t)-\mathcal A(t;f)|
 \ll (1+T_*)^{C_4} \exp(-(C_3-C_2)B).
\]
Here \(\sum_{d<2e^h}|\mu(d)|/d\ll(1+h)^2\) by \(|\mu|\le\tau\). This is a bound at the **original** final-scale B, even when t is much smaller.

Expand the difference in (4) before evaluating it. Every m satisfies \(m<2e^h\). When \(d\le Y\), the factor of \(g(t-\log(dm))\) contains \(\chi(dm/e^h)-\chi(m/e^h)\), which vanishes unless \(dm>e^h\), so the input argument is below \(t-h\). When \(d>Y\), the subtraction is omitted. The first term already has \(t-\log(dm)<h\), so the data are available directly at the base height. This last distinction matters near the bottom of the recursion. Both moment integrals use only \(u\le t-h\). Extend all trial data by zero on negative u. Write
\[
 \|g\|_s=\sup_{0\le u\le s} e^{-u}|g(u)|.
\]
The operation is stable in the sense
\[
 e^{-t}|\mathcal A(t;g_1)-\mathcal A(t;g_2)|
 \le C(1+T_*)(1+h)^4 \|g_1-g_2\|_{\max(h,t-h)}.                   \tag{5}
\]
For the point evaluations the factor is at most \(1/(dm)\). For the moment integrals the difference in \(b_v\) costs at most \(T_*\|g_1-g_2\|_{t-h}\), and \(e^{-t}v|W(vmd/X)|\le \|\rho\|_\infty/(dm)\). Summing over both tables uses \(a,\mu\) bounded in absolute value by the divisor function. The suprema of the densities used below are uniform. The constant in (5) is independent of \(C_3\).

Initialize \(g=f\) through h, using only \(\lambda(n)\) for \(n\le e^h\). On each successive interval of length h put \(g(t)=\mathcal A(t;g)\). This defines a bounded measurable function on each of the finitely many intervals by finite summation and integration. For \(T_*\) sufficiently large the multiplier in (5) is at most \(T_*^2\). There are at most \(1+T_*/h\) stages, so even the sum of all amplification factors is at most \(\exp(3T_*)\) for large \(T_*\), since \(h\ge2\log T_*\). Choose \(C_3>C_2+A+6\). The true-input error estimate following (4), multiplied by the sum of the amplification factors and then by \(e^{T_*}\), now gives
\[
 |g(T_*)-f(T_*)|=O_A(e^{-A T_*}).
\]
Taking the difference of the two computed rows proves the claimed estimate. All variable input indices are below \(2e^h=O(B^{2q})\), including the base evaluations and both coefficient tables. The constant depends on the target accuracy A.

## Bump choices and the exact endpoint

For fixed \(q>1\), examples are normalized products of two translated one-sided functions \(e^{-x^{-p}}\mathbf1_{x>0}\) with \(p=1/(q-1)\), using opposite orientations to obtain compact support inside the prescribed interval. On a circle of radius \(\epsilon_p x\) about a positive real x, one may choose \(\epsilon_p>0\) so that \(\Re z^{-p}\ge c_p x^{-p}\). Cauchy's formula followed by optimization in x gives \(C^{j+1}(j!)^{1+1/p}\) for the jth derivative. The log switch may be the cumulative integral of such a bump on \((-\log2,0)\).

For the endpoint choose fixed nonnegative smooth probability densities \(\rho_0\) inside \((0,c)\) and \(\nu_0\) inside \((-\log2,0)\), with a margin \(r>0\) to the endpoints. Let \(l=2B+10\). Convolve each density with l copies of the uniform probability measure on \([-r/(2l),r/(2l)]\). Use the first resulting density for \(\rho\) and the cumulative integral of the second for the log switch. They are smooth by the original densities and remain supported inside the prescribed intervals before taking the cumulative integral. The uniform measure's distributional derivative has total variation \(2l/r\). Differentiate distinct copies to bound the jth derivative for every \(j\le l\) by \(C^{j+1}(B+1)^j\), retaining uniform suprema by convolution with probabilities. All integration-by-parts estimates needed in (3) use at most l derivatives. This proves the varying-bump endpoint with \(q=1\) in the estimates, giving \(O((\log Z)^2)\) input height.

That family may be chosen once for an entire shell with comparable \(\log Z\), taking B the ceiling of the largest log scale and enlarging the fixed constant if necessary. Thus the same probability measure can be used through the core average at a given b. The [dilation argument](Receiver.md) uses only nonnegativity, support, normalization and bounded supremum of the density at this step. A varying family is sufficient for that application. To preserve a single bump across all scales as in the original uniform test, use the fixed \(q>1\) version. No estimate on the one-sided growth of the computed quantity is implied by this reconstruction.
