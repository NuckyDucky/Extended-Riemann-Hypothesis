# How much recombining the two short tables saves

**Written result.** Use the fixed nonnegative compact Gevrey window of [Stationary](Stationary.md), normalized as there. Put \(L=\log Z,\ H\asymp L^{2q},\ h=\log H,\ q>1\) fixed. Take the fixed switch \(\chi\) there and either correction
\[
 D=(1-d^{1-s})^m,\qquad
 (d,m)=(2,2)\quad\text{or}\quad (5,1).
\]
Write \(c_i\) for the coefficients of \(DF_i\), \(b_i(n)=c_i(n)\chi(n/H)\), and
\[
 \ell_i=b_i^{*-1}*(b_i\log),\quad
 \Delta(n)=\ell_0(n)-\ell_1(n),\qquad
 V_\pm=\sum_n(\pm\Delta(n))_+ W(n/Z).
\]
All word lengths have been added at each product, and both rows have been subtracted, **before** the positive or negative part is taken. For each of the two signs,
\[
 \boxed{\quad m\ \le\
 \liminf_{Z\to\infty}\frac{\log(V_\pm/Z)}{L\log h/h}
 \ \le\ \limsup_{Z\to\infty}\frac{\log(V_\pm/Z)}{L\log h/h}
 \ \le\ m+1 .\quad}                                               \tag{1}
\]
The lower bound uses the actual short polynomials, including their common correction. In particular the absolute budget after combination is \(Z^{1+o(1)}\), yet exceeds \(Z(\log Z)^A\) for every fixed A. For comparison the sum of the unsigned words in [Words](Words.md) before gathering products has a strictly larger fixed exponent, proved in [JointWords](JointWords.md). The constants in (1) need not describe other compression procedures.

The already proved transfer, for any requested A and sufficiently large fixed H multiplier, gives
\[
 V_+-V_- -Z = T_0(Z)-T_1(Z)+O_A(Z^{-A}).
\]
Thus (1) is a bound and an obstruction for a genuine joint table. It does not imply a power saving on this centered difference. Both signs still have to cancel across different products. No critical-strip hypothesis is used.

## An upper bound by a tail inverse

In the Dirichlet convolution norm \(\|f\|_\sigma=\sum |f(n)|n^{-\sigma}\), put \(\sigma=1+\alpha\), \(0<\alpha<1\). The ellipse area estimate gives \(\sum_{n\le x}a_0(n)\ll x\). The Euler table gives \(|a_i|\le a_0\) and \(\|\mu_i\|_\sigma\le F_0(\sigma)\ll1/\alpha\) for the full inverse \(\mu_i\). Indeed the absolute coefficients of each local inverse are bounded by the coefficients of the mass series. Also \(\|D^{-1}\|_\sigma=(1-d^{-\alpha})^{-m}\ll\alpha^{-m}\).

Let \(u(n)=1-\chi(n/H)\) and \(\delta_i=c_i-b_i\). In the expressions below a polynomial stands also for its coefficient table. Then
\[
 \delta_i=D*(u a_i)+e_i,\qquad
 e_i(n)=\sum_{j=1}^m(-1)^j\binom mj d^j a_i(n/d^j)
              [u(n)-u(n/d^j)].
\]
Each bracket is supported in \(H<n<2d^mH\), giving \(\|e_i\|_\sigma\ll H^{-\alpha}\) by the area estimate. Partial summation gives \(\|u a_i\|_\sigma\ll H^{-\alpha}/\alpha\). Hence
\[
 \|c_i^{*-1}*\delta_i\|_\sigma
 \ll H^{-\alpha}(\alpha^{-2}+\alpha^{-m-1}).
\]
For \(\alpha=(m+1)\log h/h\) this tends to zero. The geometric inverse shows \(\|b_i^{*-1}\|_\sigma\ll\alpha^{-m-1}\). Since \(\|b_i\log\|_\sigma\ll\alpha^{-2}\), Rankin's bound on \(n\le Z\) gives the upper half of (1). This also gives a stationary error amplification bound \(O(Z^{1+\alpha}\alpha^{-m-1})\) for simultaneous unit errors at all states in each unnormalized recursion, by applying the same inverse to the errors.

## A restricted set of products that survives recombination

Fix \(0<\theta<1\) and \(K>0\). Use the distinct notation
\[
 Y=\exp(h^\theta),\quad \sigma=1+K/h,\quad
 S=\{d\}\cup\{7\le p\le Y\text{ prime}:a_0(p)=2\}.
\]
Take \(P\) to be the turn primes in \([c_1H,c_2H]\) where \(1<c_1<c_2<2\) are fixed with \(\chi\ge\kappa>0\) on that interval in scaled units. Such constants exist by continuity at 1. [FixedK](FixedK.md) proved the prime estimates for both forms. In particular \(a_0(p)-a_1(p)=3\) on turns and zero elsewhere, giving
\[
 |P|\asymp H/h,\quad
 \sum_{\substack{7\le p\le Y\\a_0(p)=2}}\frac2p=\log\log Y+O(1),\quad
 \sum_{\substack{7\le p\le Y\\p\ {\rm turn}}}1/p=\tfrac13\log\log Y+O(1).
\]
Only primes through \(2H\) enter this argument at scale Z.

Restrict n to primes in \(S\cup P\). Count exactly r factors from P with multiplicity. Let \(\epsilon\) be completely multiplicative, \(-1\) on \(S\setminus\{d\}\) and \(+1\) on d and P. Define
\[
 A_i(s)=\sum_{p\mid n\Rightarrow p\in S} b_i(n)\epsilon(n)n^{-s},
 \qquad
 U(s)=\sum_{p\in P}\chi(p/H)p^{-s}.
\]
No slot containing a prime in P can contain any other factor since \(2p>2H\). Thus after twisting and marking each P prime by a formal variable w the two polynomials are \(A_0+2wU\) and \(A_1-wU\). Restriction to a prime alphabet commutes with convolution. Extracting \([w^r]\) in the **difference of logarithms** gives for \(r\ge1\)
\[
 \frac{(-1)^{r+1}}r
       \left[\left(\frac{2U}{A_0}\right)^r-
             \left(\frac{-U}{A_1}\right)^r\right].                  \tag{2}
\]
The coefficient of each n here equals \(\epsilon(n)\Delta(n)/\log n\) on the restricted set, and is zero elsewhere. All multiplicities, including repeated primes, are already present. No factor of \(r!\) needs to be inserted. Thus a signed test of (2) times \(\log n\) gives a lower bound on the absolute variation of the true recombined table.

## Control of the short denominators

Write \(A_i^*\) for the uncut twisted series on S. The asterisk here means removal of the switch. The Euler table gives
\[
 A_i^*(s)=\frac{(1-d^{1-s})^m}{P_{id}(d^{-s})}
                \prod_{p\in S\setminus\{d\}} P_{ip}(-p^{-s})^{-1},
 \qquad P_{ip}(x)=1-a_i(p)x+(a_0(p)-1)x^2 .
\]
For clarity, the prime d can be inert or a turn. The factors \(P_{id}(d^{-s})\) and their reciprocals are uniformly bounded on the lines considered. At \(\Re s\ge1-1/\log Y\) the absolute sum for \(A_i^*\) is at most \(h^C\). Indeed each small prime contributes at most \((1-p^{-1+1/\log Y})^{-2}\), with \(p^{1/\log Y}\le e\), and the d factor costs a bounded constant. Consequently on the whole line \(\Re s=\sigma\)
\[
 \|A_i^*-A_i\|_\sigma\ll h^C \exp(-h^{1-\theta}).
\]
Here the norm refers to coefficients. Both full inverses have norm \(O_K(h^{m+C})\) by the Euler products. The convolution geometric series therefore makes (2) absolutely convergent there. It also gives \(A_i/A_i^*=1+O_N(h^{-N})\) for every fixed N, uniformly in height. The analogous pointwise approximation holds throughout \(\Re s\ge1+K/(2h)\), and derivatives on the original line follow by Cauchy's formula. **This relative error is used for one factor only.** Raising the approximation directly to r would require an unjustified precision.

Put \(M=2U(\sigma)/A_0(\sigma)>0\). At the real point
\[
 U(\sigma)\asymp_K 1/h,\qquad
 A_0(\sigma)^{-1}\asymp_K h^m\log Y,\qquad
 \log M=(m-1+\theta)\log h+O_K(1).
\]
Indeed the small split inverse is \(\prod(1+p^{-\sigma})^2\), and replacing \(1/p\) by \(p^{-\sigma}\) costs \(O_K(\log Y/h)\) in the logarithm, by partial summation. For all real t,
\[
 \frac{|U(\sigma+it)/A_1(\sigma+it)|}{M}
 \ll_K \exp\left(-\sum_{\substack{p\in S\setminus\{d\}\\ p\ {\rm turn}}}p^{-\sigma}\right)
 =o(1).
\]
In fact the absolute inverse at such p costs \(1+p^{-\sigma}+p^{-2\sigma}\), compared with \((1+p^{-\sigma})^2\). Other small split primes do not increase the ratio. At d the inverse on this line costs at most \(O_K(h^m)\). This handles the whole second row even when its individual d factor is larger.

## Localization of the signed mass test

Set \(R(s)=2U(s)/A_0(s)\), \(f(t)=R(\sigma+it)/M\). The following estimates concern the actual finite cutoff. In a disk \(|s-\sigma|\le c/h\), for sufficiently small fixed c depending on K, choose the analytic logarithm real at the center. Then
\[
 \mu=-(\log R)'(\sigma)=(1+m/K+o(1))h,\qquad
 v=(\log R)''(\sigma)=(m/K^2+o(1))h^2,\qquad
 |(\log R)'''|\ll_K h^3 .
\]
To see this, \(U(s)e^{hs}\) has positive terms at \(\sigma\) and frequencies between \(\log c_1\) and \(\log c_2\), giving bounded logarithmic derivatives to these orders near the center. The small prime logarithmic derivatives of order j cost \(O_j((\log Y)^j)\) by partial summation of the split prime estimate. The fixed local numerator at d is bounded away from zero there. The factor \((1-d^{1-s})^{-m}\) contributes \(-mh/K+O(1)\) and \(mh^2/K^2+O(1)\) to the first two derivatives. The short denominator errors have the derivative precision just proved. Thus, shrinking c if necessary,
\[
 f(t)=\exp(-i\mu t-vt^2/2+O_K(h^3|t|^3)),\quad
 |f(t)|\le e^{-c' h^2t^2}\qquad (|t|\le c/h).                     \tag{3}
\]

For all t the full inverse ratio at d is at most one in modulus. For \(d=5\) its power series is \((1-x^2)/(1-5x)\) with nonnegative coefficients, and for \(d=2\) it is \((1-x)^2/(1-2x)^2\), also with nonnegative coefficients. The small split inverses likewise have nonnegative twisted coefficients. Consequently
\[
 |f(t)|\le (1+O_N(h^{-N}))\, |U(\sigma+it)|/U(\sigma).
\]
On \(c/h\le |t|\le t_0\), with \(t_0>0\) fixed sufficiently small, the d factor alone gives \(|f(t)|\le1-\eta\) for a fixed \(\eta>0\). In detail its denominator ratio is bounded by
\[
 \left(1+
 \frac{2d^{-K/h}(1-\cos(t\log d))}{(1-d^{-K/h})^2}\right)^{-m/2}.
\]
This is bounded away from one for \(|t|\ge c/h\) in that range, and its local numerator ratio is \(1+O(t_0)\). Choose \(t_0\) accordingly.

For \(t_0\le |t|\le H^{7/8}\), within any circular arc of radius \(\delta/h\) the phases \(t\log n\bmod 2\pi\), \(c_1H\le n\le c_2H\), occur for at most
\[
 O_{t_0}(\delta H/h+1+|t|)
\]
integers. This follows by counting the \(O(1+|t|)\) preimage intervals, each of length \(O(\delta H/(h|t|))\). Choose \(\delta>0\) sufficiently small. At least half the primes in P then lie outside the arc about the argument of the resultant, and the weights are comparable. Taking real parts in that direction gives
\[
 |f(t)|\le 1-c''/h^2\qquad (t_0\le |t|\le H^{7/8}).                \tag{4}
\]
This uses cardinality alone once the size of P is known.

Choose a fixed nonnegative nonzero \(V\le W\) supported in a closed subinterval where W is positive, with Mellin transform and its first derivative bounded by \(C\exp(-c|t|^{2/3})\) uniformly on the lines used. For example in the logarithmic variable use a small multiple of \(\exp(-1/(x-a)^2-1/(b-x)^2)\) inside \((a,b)\), extended by zero. Cauchy's estimate with radius a sufficiently small constant times the nearer endpoint distance yields \(C^{j+1}(j!)^{3/2}\) for the derivatives, also after multiplying by \(e^{\sigma x}\) or \(xe^{\sigma x}\). Integration by parts with \(j\asymp |t|^{2/3}\) gives the stated bound.

Take r nearest to \(L/\mu\), so \(r\asymp L/h\). Mellin inversion of the first power in (2), with test \(\log n\, V(n/Z)\) and excluding its prefactor, gives
\[
 \frac{Z^\sigma M^r}{2\pi}\int_{\mathbb R}
     e^{itL} f(t)^r
     \big[L\widehat V(\sigma+it)+\widehat V'(\sigma+it)\big]dt
 =
 (1+o(1))\frac{Z^\sigma M^r L\widehat V(1)}{\sqrt{2\pi r v}} .
\]
Indeed rescale by \(t=y/\sqrt{rv}\) in (3). The phase from \(L-r\mu=O(h)\) vanishes in the limit and the Gaussian bound gives domination. The two intermediate ranges are negligible by the fixed gap and (4), since \(r/h^2\gg L/h^3\). Above \(H^{7/8}\) even \(2^r\) is absorbed by \(e^{-c H^{7/12}}\), since \(H\gg L^2\). The second row term in (2) is negligible by its uniform ratio \(o(1)\) and absolute integrability of the test.

## Conclusion and scope

The absolute variation \(V_++V_-\) dominates the absolute value of this twisted test divided by r, after subtraction of the second row. Therefore
\[
 \liminf \frac{\log((V_++V_-)/Z)}{L\log h/h}
 \ge \frac{m-1+\theta}{1+m/K}.
\]
Let \(\theta\uparrow1\) and \(K\to\infty\) through fixed choices. The signed difference is \(O(Z\log Z)\) by the previously proved transfer and the elementary pointwise bound \(|\Lambda_i(n)|\ll\log n\). In particular each sign accounts for \((1/2+o(1))\) of the variation, proving (1). The lower proof for total variation itself only needs \(H\gg L^2\), \(h\asymp\log L\), a fixed positive subwindow and a fixed positive switch interval. The use of the transfer for the last sign comparison assumes its stated cutoff accuracy.

The lower construction is sensitive to the correction and the taper. It proves a barrier to taking absolute values of the recombined coefficients for these specific short tables. It supplies no lower bound for the centered prime discrepancy. The analytic Taylor expansion here is at a real point to the right of 1 with an explicitly chosen multiplicative twist, and needs no knowledge of field zeros.

**Prior check.** The project research guide, Night prior search and loaded discovery from EllipseInverse30.signed_inverse were consulted. The first bridge, E31.Double.two_fixed, uses E31.Pair.prime_178481 and E31.Double.two_turn_divisors for fixed divisibility, giving simultaneous representation and coefficient damping when \(47\cdot178481\mid n\). The full loaded audit found both paths with zero missing dependencies and reported graph back edges. This was a loaded-environment audit, with no replay. The fixed divisibility premise supplies neither the moving restricted alphabet nor its shell estimate. The signed inverse history and fingerprint checks do not certify this written proof. No Lean build or registry edit was performed.
