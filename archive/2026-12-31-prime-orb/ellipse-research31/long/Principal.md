# Removing every low principal-prime count from the coupled long test

31 December 2026. Written proof. The accompanying exact computations test the finite identities. There is no Lean or bounty claim here.

## Result and scope

Use the form coefficients, inverse coefficients \(\mu_i\), prime powers \(\Lambda_i\), and normalized smooth sum \(T_i\) of [Long](../../ellipse30/Long.md), with row 0 mass and row 1 signed. Call an unramified split prime principal when its two degree-one entries are \((2,2)\). Write
\[
  h_z(d)=\#\{p>z:\ p\text{ principal},\ v_p(d)=1\},\quad
  A_r(h)=\sum_{j=0}^r(-1)^j{r\choose j}(1-3j)^h.
\]
Fix \(1/2<\sigma<1,\ 0<\delta<1,\ c>0\). Choose a nonnegative smooth probability density \(\rho\) of Gevrey order 2 compactly supported in \((0,c)\). The bump is independent of all scales. Take \(W(x)=\rho(-\log x)/x,\ L=\log Z\). For \(z\ge23,\ r\ge1\) integral in r, put
\[
 \mathcal E_1=r\log(2r)+r z^{1-\sigma}/\log z+
              r^{1/\sigma}/\log(2r).
\]
For each \(i\), an explicit kernel \(K_{i,r}\) below satisfies
\[
 T_i(Z)=\sum_{Z^{1-\delta}\le d\le Z}
   \mu_i(d) A_r(h_z(d)) K_{i,r}(d/Z)
   + O_{\sigma,\rho,\delta}(Z^\sigma\exp(C_{\sigma,\rho,\delta}\mathcal E_1)) .       \tag{1}
\]
Here \(Z>e^c\) and the estimate is asymptotic for large Z. Crucially \(A_r(h)=0\) for all \(0\le h<r\), regardless of the number of nonprincipal split primes. For \(r=3\) the residual has **at least three principal split primes occurring exactly once**, which excludes the entire two-single-prime block. Odd populations can re-enter. This is a replacement for the old even-block sum up to a controlled error. It does not bound the two-prime block separately.

For \(z=L^2\) the error is \(Z^{\sigma+o(1)}\) if \(r=o(L^{2\sigma-1}\log L)\). For fixed z the same holds if \(r=o((L\log L)^\sigma)\). The more flexible version below can trade distinctness for multiplicity and increase r to \(o(L/\log L)\).

For the test in [Long, (5)](../../ellipse30/Long.md), fix \(q>1\) integral, \(J\ge1\) fixed as in that note, \(c>0\), \(m=b^J=q^u\), \(b\) sufficiently large admissible. Take
\[
  \tfrac12<\sigma<\tfrac12+\frac{49}{2J+102}, \quad m^2 b^{98}\le Z\le m^2 b^{102}.
\]
In the above ranges the error is uniformly \(o(\sqrt Z b^{49})\), because \(Z^{\sigma-1/2+o(1)} \le b^{(2J+102)(\sigma-1/2)+o(1)}\). Subtract (1) for the two rows. The new difference equals \(2(B_0-B_1)+o(\sqrt Z b^{49})\) by the earlier reduction. Thus the same one-sided inequality with an adjustable constant is necessary and sufficient for (5) with this bump and these parameters. The actual Lean [ScaleParams](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) restricts \(J\ge100000\). The earlier uniform test suffices for a dilation dip under the local identification stated in [AggregateLift](../../orb-three29/AggregateLift.md). This calculation supplies neither the one-sided inequality nor a uniform-window positive-part estimate.

## The common kernels

The arithmetic inputs are the two Euler tables in [EllipseInverse30](../../ellipse-inverse30/README.md). The analytic facts needed are polynomial vertical growth on fixed strips, an entire \(F_1\), and an \(F_0\) with only the simple pole at 1 of residue \(R=3\pi/\sqrt{23}\). To check these, write each form as \(v^tGv\) with determinant \(23/4\). Poisson on the two-dimensional Gaussian yields
\(\Theta_G(t)=t^{-1}(\det G)^{-1/2}\Theta_{G^{-1}}(1/t)\)
with the \(\pi\) in the Gaussian. Splitting the Mellin integral for \(\Theta_G-1\) at 1 gives two exponentially decaying integrals plus
\((\det G)^{-1/2}/(s-1)-1/s\) for the completion by \(\pi^{-s}\Gamma(s)\). In addition to giving the residue, the split expression is invariant under exchanging G with its inverse and s with \(1-s\), up to the determinant factor. Absolute convergence to the right of 1 and Stirling on the reflected line give polynomial bounds on the edges of any enlarged strip. After pole removal divide by a sufficiently high power of \(s+D\) with \(-D\) outside the strip and multiply by \(e^{\epsilon s^2}\). The split representation has at most exponential growth at height t after division by gamma, so the maximum principle and \(\epsilon\downarrow0\) give polynomial bounds throughout. Cauchy gives the derivative bounds.

We also need \(F_1(1)\ne0\). One short check uses the written unweighted estimate \(|S(x)|\le\sqrt x\) of [Review §1](../../digest31-review/Review.md), where \(S\) is the ordinary signed prefix. Directly through 36 the positive entries are \(1,6,8,23,25,26,27\), the negative entries \(2,3,13,16,24,29,31\), all of magnitude one. Thus
\[
 F_1(1)=H_a(36)-S(36)/36+\int_{36}^\infty S(t)t^{-2}\,dt
 \ge H_a(36)-1/3>0.
\]
For an independent check, each form \(a x^2+xy+b y^2\) has horizontal length
\(2\sqrt{\max(0,t-23y^2/(4a))}/\sqrt a\) and at most \(2\sqrt{8t/23}+1\) possible integer rows. Each closed interval contributes error at most one. The sum of the lengths differs from the integral by at most the central length, by summing the two monotone halves and counting the center once. Both areas equal \(2\pi t/\sqrt{23}\) and the origins cancel. This gives \(|S(t)|\le 5\sqrt t\) for \(t\ge1\). [Verify.py](Verify.py) checks
\(H_a(1024)-S(1024)/1024>10/32+1/20\) in rational arithmetic. The corresponding integral error is at most \(10/32\). Thus \(F_1(1)>1/20\) independently of the sharp estimate.

Put \(w=s-1,\ \eta_i=[i=0]\) and define the Taylor coefficients \(\gamma_{i,l}\) at zero by
\[
 -F_i'(1+w)/F_i(1+w)-\eta_i/w=\sum_{l\ge0}\gamma_{i,l}w^l.
\]
Only a fixed neighborhood of zero is used. Analyticity there gives \(|\gamma_{i,l}|\le C^{l+1}\). With \(\mathcal D=-x\partial_x-1,\ V(x)=x^{-1}\int_x^\infty W(t)\,dt\), set
\[
 K_{i,r}(x)=\sum_{n\ge1}a_i(n)
  \left((\log n)W(nx)-\eta_i V(nx)
       -\sum_{l=0}^{r}\gamma_{i,l}(\mathcal D^l W)(nx)\right).
\]
Its Mellin transform is \(\widehat W(s)\Phi_{i,r}(s)\) where
\[
 \Phi_{i,r}=-F_i'-F_i\left(\eta_i/w+\sum_{l=0}^r\gamma_{i,l}w^l\right).
\]
This is entire and vanishes at 1 to order at least \(r+1-\eta_i\). The kernels vanish for \(x\ge1\). For \(Z>e^c\),
\[
 \sum_d\mu_i(d)K_{i,r}(d/Z)=T_i(Z)
\]
exactly, by the convolution unit, since \(V(1/Z)=Z\) and every derivative of W vanishes there. This freedom to change the kernel applies to the full row before imposing any count restrictions.

For specificity choose \(\rho\) proportional to \(f(t-a)f(b'-t)\) with \(0<a<b'<c\), \(f(y)=e^{-1/y}\) on \(y>0\) and zero otherwise. Cauchy on \(|w-y|=y/2\) gives a derivative bound \(n!(2/y)^n e^{-2/(9y)}\), bounded by \(C^{n+1}(n!)^2\) by optimizing in y. The same order holds for the product and the fixed exponential factor in \(\widehat W(s)=\int\rho(t)e^{-(s-1)t}dt\). Integrating by parts \(n\asymp\sqrt{|\Im s|}\) times, with a small implied constant, gives \(O(e^{-c_1\sqrt{|\Im s|}})\) on fixed vertical strips. This pays for any factor \((2+|\Im s|)^{O(r+1)} C^{r+1}\) in a vertical integral at cost \(\exp(O(r\log(2r)))\), by substituting the square root of the height. For fixed r ordinary smoothness suffices. The shift to any fixed \(-N<0\) yields
\[
 |K_{i,r}(x)|\le x^N\exp(O_{N,\rho}(r\log(2r))).
\]

## A capped multiplicity version

Take \(1\le B\le r\). For \(0\le j\le r\) define the multiplicative \(f_{i,j}\) by keeping the inverse Euler polynomial \(P_{ip}\) at every prime except the principal \(p>z\). There the polynomial is
\[
 U_{j,B}(T)=(1-T)^2+\sum_{k=1}^B T^k [T^k]\big((1-T)^{2-6j}-(1-T)^2\big).
\]
Then \(f_{i,0}=\mu_i\). Put \(R_{i,r,B}=\sum_{j=0}^r(-1)^j{r\choose j}f_{i,j}\).
At \(B=1\) we recover exactly \(\mu_i(d)A_r(h_z(d))\). At \(B\ge2\) any principal \(p>z\) occurring beyond exponent B kills the coefficient. Otherwise its coefficient at exponent k has degree at most k in j. Finite differences show that survival requires **at least r principal occurrences above z counting multiplicity, spread across at least \(\lceil r/B\rceil\) distinct primes**. The bound for B=1 concerns singles only, with squares allowed unchanged.

For \(1\le j\le r\), on \(\Re s>1\) the series for \(f_{i,j}\) is
\[
 F_0^{j-\eta_i} F_1^{2j-(1-\eta_i)} C_{i,j,B}(s).
\]
Indeed \(D=F_0 F_1^2\) has local factors at principal, turn, inert and ramified primes
\[
 (1-T)^{-6},\quad (1-T^3)^{-2},\quad(1-T^2)^{-3},\quad (1-T)^{-3}.
\]
Only the first has a linear term away from 23. At unmarked primes the correction is \(D_p^{-j}\), meaning the j-th power of the indicated local denominator. At principal \(p>z\) the correction is \(U_{j,B}(T)(1-T)^{6j-2}\). In particular both exponents of F are nonnegative. No reciprocal is continued through a zero. For all \(\Re s\ge\sigma\),
\[
 \log^+|C_{i,j,B}(s)|\ll_\sigma
 r+r z^{1-\sigma}/\log z+
 r\frac{(r/B)^{1/\sigma-1}}{\log(2r/B)}.                    \tag{2}
\]
The same bound holds for the logarithm of the absolute coefficient majorant of C at \(\sigma\).

Here are details of the uniform estimate. Put \(x=p^{-\sigma},\ A=6j-2\). The unmarked primes cost \(O_\sigma(r(1+\sum_{p\le z}p^{-\sigma}))\) by their displayed factors. For a marked prime the local absolute coefficient norm at x is at most \((1+x)^A((1-x)^{-A}+x^2)\), hence its log is \(O(rx)\). The correction differs from 1 by the omitted tail times \((1-T)^A\), plus \(T^2(1-T)^A\) only if \(B=1\). At \(y=B/(20r)\le1/20\) the norm of this difference is bounded by \(e^{C_0 B}\) with an absolute \(C_0\), by the same estimate. All terms of the difference have degree at least \(B+1\), giving norm at x bounded by \((C_2 r x/B)^{B+1}\) when \(x\le y\), with \(C_2\ge20\) absolute. Split at \(Y=(2C_2r/B)^{1/\sigma}\). Up to Y the total log is \(O_\sigma(rY^{1-\sigma}/\log Y)\) by Chebyshev and summation by parts. Beyond Y it is
\[
 \ll \sum_{p>Y}(Y/p)^{2\sigma}\ll_\sigma Y/\log Y
\]
by dyadic summation. This is absorbed by the previous bound since \(r/Y^\sigma=B/(2C_2)\). This proves (2), absolute convergence and analyticity on the open half-plane right of \(1/2\).

Shift the Mellin integral of \(f_{i,j}\) against \(K_{i,r}\) from 2 to \(\sigma\). The only possible pole at 1 has order at most \(j-\eta_i\), and \(\Phi_{i,r}\) cancels it. The growth bounds, (2), and the Gevrey integral give
\[
 \left|\sum_d f_{i,j}(d)K_{i,r}(d/Z)\right|
 \le Z^\sigma\exp(O_{\sigma,\rho}(\mathcal E_B)),\quad
 \mathcal E_B=r\log(2r)+r z^{1-\sigma}/\log z+
 r\frac{(r/B)^{1/\sigma-1}}{\log(2r/B)} .
\]
The factor \(2^r\) in summing over j is absorbed. For the truncation \(d<Z^{1-\delta}\), the positive series \(\sum |f_{i,j}(d)|d^{-2}\le e^{O(r)}\) follows locally from the inverse coefficients and the marked positive series at \(p^{-2}\). Thus the omitted contribution is \(O(Z^{2-N\delta}e^{O_{N,\rho}(r\log(2r))})\). Fix N sufficiently large depending on \(\delta\) and allow a \(\delta\)-dependent implied constant in the exponential. This proves (1) with \(R_{i,r,B}\) and \(\mathcal E_B\) in place of its coefficient and cost. When \(\mathcal E_B=o(L)\) the truncation is smaller than any prescribed inverse power by choosing N first. At \(B=r\), fixed z, one may take \(r=o(L/\log L)\). With \(z=L^2,\ B=1\), the exponent \(2\sigma-1<\sigma\) ensures that \(r=o(L^{2\sigma-1}\log L)\) satisfies every cost condition. Constants may depend on fixed \(\sigma,\rho,\delta\).

## The sign and the price

For \(h\ge r\),
\[
 (-1)^{h+r}A_r(h)=h![x^h]e^{-x}(e^{3x}-1)^r>0.
\]
Indeed \((e^{2x}-e^{-x})(e^{3x}-1)^{r-1}\) has positive coefficients from degree r on. Thus the principal singles lose their alternating sign, equally in both rows, and the first surviving amplitude is \(3^rr!\). For \(B\ge2\) the principal part has sign \((-1)^r\) or vanishes. To see this for a fixed collection of marked primes use the multivariate product \(H=\prod_p (1-T_p)^{-6}\). Before taking coefficients through degree B in each variable, the binomial combination is
\[
 (-1)^r\prod_p(1-T_p)^2(H-1)^r.
\]
The factor \(\prod_p(1-T_p)^2(H-1)\) has nonnegative coefficients because each positive local coefficient of \((1-T)^{-4}\) dominates the absolute value of the corresponding coefficient of \((1-T)^2\), and constants cancel. The other \(r-1\) factors are nonnegative.

In either version, write \(t\) for the number of turn primes occurring to exponent one, including small primes. At every d, \(R_{1,r,B}(d)=(-1/2)^tR_{0,r,B}(d)\), directly from the local factors. The remaining joint expression therefore uses a **single** exterior table times
\[
 K_{0,r}(d/Z)-(-1/2)^t K_{1,r}(d/Z).
\]
This identity preserves the arithmetic labels. The kernel can change sign. In particular the mass kernel has integral zero. A nonnegative absolute comparison does not follow. Even at fixed r the weights can grow as \((3r-1)^h\), and the obstruction has moved to a weighted high-count population. Nothing in (1) estimates its one-sided size.

## Discovery trail

The loaded 4.37 declaration EllipseLong30.parity_transfer (project ellipse-long30-beaf74f1e9, revision 17a3027aa138d48ebbe067a0a67cb468ac4374eac4add8e44e6f12c86b61e714) supplies a finite identity and a conditional bound. Discovery found its local parity_identity and no bridge. The type search “Even parity_transfer”, historical lookup and equivalents query were scoped to these leads. The private Night preview searches “signed ellipse long factor” and “parity_transfer” gave no exact preview. Searches for matching interpolation language in ellipse30, ellipse-inverse30, hex-window and orb-three29 included Vandermonde reconstructions, without establishing priority.

The first cross-project route from PhaseSigned29.strict_of_window was [PhaseCombine29.routes](../../phase-combine29/PhaseCombine29.lean), which actually calls PhaseOrdinary29.arithmetic (PhaseSeries29.ordinary_of_series h) on one branch. Its input is SeriesBound on that branch and its conclusion ArithmeticBound. The full direct audit of revision 6e9e1ee97db9069ef1bf659eb359bee7e8a13bd23769f665ab689525f85e37e5 found both required direct edges, 45,077 reached, zero missing, standard axioms, no independent replay. This supplies no estimate for (1). No assumptions of that route enter the proof. See the exact [window definition](../../phase-signed29/PhaseSigned29.lean) for the positive-part mask and different prime weight.
