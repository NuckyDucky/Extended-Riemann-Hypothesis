# From the Poisson mode to power-scale tails by a tilted prime law

Written independent route, 31 December 2026. This starts with the actual corrected kernels and the prime sums in [FixedK](../long/FixedK.md). It uses a local central limit argument for independent draws of a large split prime, with an explicit control of collisions and all Fourier frequencies. The density approximation is for a smoothed test. An unsmoothed local limit theorem for these discrete random variables is neither assumed nor asserted.

Use \(C_k=B_{0,k}-B_{1,k}\) as in [Population](../obstruction/Population.md) and \(L=\log Z,\ z=L^2,\ \ell=\log z=2\log L\). Thus \(B_{i,k}\) uses the inverse \(\mu_i(d)\), the original \(K_i(d/Z)\), the count of exactly k rational primes above z occurring to exponent one, and the cutoff \(Z^{1-\delta}\le d\le Z\) for fixed \(\delta>0\). Let \(\lambda\) retain its finite definition in Population; only \(\lambda\sim\log L\) is needed here. Fix \(0<\epsilon<1\). Consider the full range
\[
 k/\lambda\longrightarrow\infty,\qquad  k\le(1-\epsilon)L/\ell .
 \tag{1}
\]
All limits below are uniform in the sequential sense in (1). Constants may depend on the fixed kernel and \(\epsilon\).

Write
\[
 S(s)=\sum_{p>z}m(p)p^{-s},\qquad B(s)=\prod_{p\le z} P_{0p}(p^{-s}).
\]
Let \(\sigma=1+y>1\) be chosen so that the probability law
\[
 \Pr(X=\log p)=m(p)p^{-\sigma}/S(\sigma),\qquad p>z
\]
has \(\mathbb E X=L/k\). Set \(S=S(\sigma),\ V=\operatorname{Var} X,\ n=k/S\). In particular n need not be integral. The result is
\[
 \boxed{\displaystyle
 (-1)^k C_k\sim
 \frac{Z^\sigma S^k B(\sigma)\widehat K_0(\sigma)}
      {k!\sqrt{2\pi kV}} <0 .}
 \tag{2}
\]
Here the negative sign means the comparison quantity is eventually negative. In fact \(\widehat K_0(1+y)\sim\kappa y\) with \(\kappa<0\) by [MomentSign](MomentSign.md). Furthermore, for every fixed integer \(h\ge1\),
\[
 \sum_{j\ge k+h}|C_j|\ll_h n^{-h}|C_k|.
 \tag{3}
\]
Consequently on either parity the tail is dominated with relative error \(O(n^{-2})\) by its first term. Together with [Transition](Transition.md) this prices the individual populations across the entire interval from 1 to \((1-\epsilon)L/\ell\), except at a possible isolated integer in the sign transition. In particular the eventual sign law above the transition is uniform all the way to this endpoint: any failing sequence either has a subsequence of bounded \(k/\lambda\), handled there, or has a subsequence tending to infinity, handled here. This assertion does not require uniform constants in Transition as its parameter disk grows.

The estimate is for a high tail. It does **not** replace the entire even sum by that tail at power precision. The known exponentially small-in-\(\sqrt L\) bound for the complete even sum is much larger than the tails at the power threshold.

## 1. Parameters and moments

Use the prime-number estimates proved in FixedK:
\[
 \sum_{p\le x} m(p)\log p=x+O_A(x/\log^A x),\qquad
 \sum_{p\le x} a(p)\log p=O_A(x/\log^A x)
\]
for every fixed A and \(x\ge3\). In particular, for any fixed nonnegative integer j, \(0<y\le1\), \(U\ge\ell\), one has
\[
 \sum_{\log p>U}m(p)(\log p)^j p^{-1-y-i\tau}
 =\int_U^\infty v^{j-1}e^{-(y+i\tau)v}\,dv
 +O_{A,j}((1+|\tau|)U^{-A}).
 \tag{4}
\]
Apply partial summation to \(x^{-1-y-i\tau}(\log x)^{j-1}\), using the prime error with exponent \(A+j+2\); the derivative costs at most a constant times \((1+|\tau|)x^{-2-y}(\log x)^{j-1}\). For the signed prime trace the integral is absent. Endpoints at primes can be included or excluded by paying an exponentially small term. This is the sole prime distribution input in the proof.

Let \(u=y\ell\), \(E_1(u)=\int_u^\infty e^{-v}dv/v\). At a fixed \(u>0\), equations (4) for j=0,1 give \(\mathbb E X/\ell\to e^{-u}/(u E_1(u))\), which tends to 1 as \(u\to\infty\) by a change of variable \(v=u+w\) and dominated convergence. The mean tends to infinity as \(y\downarrow0\); its derivative is \(-V<0\). Thus the desired y exists uniquely and \(0<u\le C_\epsilon\). Throughout this range
\[
 S=E_1(u)+O_A(\ell^{-A})\asymp_\epsilon1+\log^+(1/u),\quad
 \mathbb E X=\frac{e^{-u}}{yS}+O_A(\ell^{-A}/S),\quad
 V\asymp_\epsilon\frac1{y^2S},\quad
 \mathbb E X^3\ll_\epsilon\frac1{y^3S}.
 \tag{5}
\]
For the lower variance bound, the integral model has
\(y^2 S V=(1+u)e^{-u}-e^{-2u}/E_1(u)+o(1)\). Its main term tends to 1 at zero and is strictly positive for every fixed positive u by strict Cauchy for the continuous density \(e^{-v}/v\) on \([u,\infty)\). Compactness suffices.

In particular \(y\asymp n/L,\ y\le C_\epsilon/\ell\). The bound \(S\ll_\epsilon\log L\) follows from \(S\ll_\epsilon1+\log^+(LS/(k\ell))\) and the elementary domination of \(\log S\) by any fixed positive multiple of S for S large. Thus \(n\to\infty\), \(n\ll_\epsilon L/\ell\), and \(y\gg L^{-1}\) eventually. We have
\[
 B(\sigma)\asymp_\epsilon\ell^{-1},\quad
 B(\sigma+i\tau)/B(\sigma)=1+O_{\epsilon,D}(\ell|\tau|)
 \quad(|\tau|\le D/\ell)
 \tag{6}
\]
for any fixed D. Indeed \(B(1)\asymp1/\ell\) by the Mertens calculation in Population, and \(|B'/B|\ll\ell\) on \(\Re s\ge1\) by the local roots and Chebyshev. On the whole vertical line the small-prime product in either row is bounded by \(\ell^{O(1)}\) by the elementary prime harmonic bound.

## 2. Independent sampling and the correction for repeated primes

For row i write \(a_0=m,\ a_1=a,\ \xi_p=m(p)-1,\ B_i(s)=\prod_{p\le z}P_{ip}(p^{-s})\); in particular \(B_0=B\). To avoid confusion \(B_{i,k}\) denotes the original sum and not this finite Euler product. With \(s=\sigma+i\tau\), define
\[
 D_{i,j}(s)=[v^j]\prod_{p>z}\big(1+v a_i(p)p^{-s}+\xi_p p^{-2s}\big).
\]
This is the large-prime Dirichlet coefficient generator after multiplying the population by \((-1)^j\). The coefficient \(\xi_p\) is retained **without** a sign flip. All these products converge absolutely on the chosen line. Restoring the small norms below the cutoff costs \(O_D(Z^{-D})\) for every fixed D even after summing absolute errors over every population, by rapid kernel decay and \(\sum_{d\le X}|\mu_i(d)|\ll X\). Mellin inversion therefore gives
\[
 (-1)^j B_{i,j}=\frac{Z^\sigma}{2\pi}
 \int_{\mathbb R} e^{i\tau L}\widehat K_i(s) B_i(s)D_{i,j}(s)\,d\tau
   +\text{cutoff error}.
 \tag{7}
\]
The transforms decay faster than any power uniformly on this strip, as in Long.

Put \(\phi_i(\tau)=S^{-1}\sum_{p>z}a_i(p)p^{-s}\). Then \(\phi_0\) is the characteristic function of \(-X\) and \(|\phi_1|\le 2/3+o(1)\) uniformly in \(\tau\) by \(3|a(p)|=2m(p)+a(p)\) and (4) at frequency zero. Factor off \(\exp(vS\phi_i)\). The remaining product is
\[
 E_i(v)=\prod_{p>z}(1+v a_i(p)p^{-s}+\xi_p p^{-2s})\exp(-v a_i(p)p^{-s}).
\]
For all \(1\le R_1\le 4n\), the sum of absolute Taylor coefficients of \(E_i-1\) weighted by \(R_1^j\) is
\[
 O((1+R_1^2)/(z\ell)).
 \tag{8}
\]
Indeed each prime contributes \(1+\) a remainder of weighted norm \(O((1+R_1^2)p^{-2\sigma})\) by cancellation of the linear term and \(4n/z=o(1)\). Chebyshev gives \(\sum_{p>z}p^{-2}\ll1/(z\ell)\), and the sum of the local errors is \(O_\epsilon(\ell^{-3})\). Expanding the absolutely convergent product proves (8), including the constant term.

For \(k\le j\le2k\), termwise extraction with \(j^{\underline d}\le j^d\) gives
\[
 \frac{j!}{S^j}D_{i,j}(s)=\phi_i(\tau)^j+
 O_\epsilon\!\left(\ell^{-3}\big(|\phi_i(\tau)|^{j/2}+2^{-j/2}\big)\right).
 \tag{9}
\]
For degrees \(d\le j/2\) use (8) at \(R_1=j/S\), for larger degrees at \(R_1=2j/S\), gaining \(2^{-j/2}\). For any j a crude majorant is \(|D_{i,j}|\ll S^j/j!\) by choosing the j distinct primes and then summing squares absolutely. This completes the link to independent samples.

## 3. A local central limit calculation on the log scale

Write \(\phi=\phi_0\) and \(w=(kV)^{-1/2}\asymp y/\sqrt n\). We show
\[
 \int_{\mathbb R} e^{i\tau L}\widehat K_0(s)B(s)\phi(\tau)^k\,d\tau
 \sim\sqrt{2\pi}\,w B(\sigma)\widehat K_0(\sigma),\qquad
 \int_{\mathbb R}|\widehat K_0(s)B(s)|\,|\phi(\tau)|^{k/2}d\tau
 \ll w B(\sigma)y .
 \tag{10}
\]
The second estimate is essential because the mass kernel has a zero at 1. The comparison size on its right is \(\asymp y^2/(\ell\sqrt n)\gg L^{-4}\). The corresponding absolute integral with \(\phi_1\) and its own kernel and product is smaller than any fixed negative power of L by (1), (6) and the uniform bound on \(|\phi_1|\).

**Central region \(|\tau|\le c y\).** For sufficiently small \(c=c_\epsilon>0\) the centered characteristic function has logarithm
\[
 \log(e^{i\tau\mathbb E X}\phi(\tau))
 =-\tfrac12 V\tau^2+O_\epsilon(|\tau|^3/(y^3 S)).
\]
This follows by the order-three remainder of the exponential for real arguments, (5), and the Taylor estimate for \(\log(1+v)\) near zero. Therefore \(|\phi|^{k/2}\le\exp(-c' kV\tau^2)\). For fixed r and \(\tau=wr\), \(e^{i\tau L}\phi^k\to e^{-r^2/2}\) since \(k\mathbb EX=L\) and the cubic error is \(O_\epsilon(|r|^3/\sqrt n)\). Equations (5),(6) give \(B(\sigma+iwr)/B(\sigma)\to1\); the kernel ratio likewise tends to one since \(w/y\to0\) and \(\widehat K_0(1+y)\sim\kappa y\). Both ratios are bounded on the central region. Gaussian domination now proves (10) there.

**Intermediate frequencies.** Throughout \(cy\le|\tau|\le1\) we first have
\[
 |\phi(\tau)|\le1-c'/S
 \tag{11}
\]
for some \(c'>0\) depending on c and \(\epsilon\). Choose \(D>C_\epsilon+1\), and restrict the prime sum to \(D/y<\log p\le2D/y\). Its mass before normalization tends to \(\int_D^{2D}e^{-v}dv/v>0\) by (4). On this interval the oscillating integral has frequency \(\tau/y\), bounded away from zero. Its modulus is strictly smaller than the mass by the strict triangle inequality, with uniform gap by continuity on compact frequency intervals and integration by parts at large frequencies. Equation (4) is uniform here. The complementary sum costs at most the remaining mass. Thus (11) holds. In particular the region \(cy\le|\tau|\le Dy\) costs \(O_\epsilon(B(\sigma)y^2 e^{-c''n})\) by (6), after any fixed enlargement of D.

For \(Dy\le|\tau|\le1/\ell\), if nonempty, split at \(\log p=1/|\tau|\). The first part has modulus at most \(\log(1/(\ell|\tau|))+O(1)\) by (4) at zero; for the second integrate by parts in (4) to get \(O(1)\). Since \(S=\log(1/(y\ell))+O(1)\) here, enlarging D once for all gives
\[
 |\phi|^{k/2}\le (|\tau|/y)^{-n/4}.
\]
Now \(|\widehat K_0(s)|\ll y+|\tau|\) and \(|B(s)|\ll B(\sigma)\) on this interval. Its contribution is at most
\(O(B(\sigma)y^2\int_D^\infty (1+v)v^{-n/4}dv)=o(B(\sigma)y^2/\sqrt n)\).
Finally \(1/\ell\le|\tau|\le1\) has \(|\phi|\le C/S\) by integration by parts on the whole interval of (4). Together with (11) this bounds \(|\phi|\) by a constant strictly below one whenever \(|\tau|\ge cy\). Thus that contribution is smaller than every negative power of L by (1). If these regions overlap, one only needs the indicated upper bounds.

**Frequencies \(1\le|\tau|\le L\).** A PNT with constant frequency error is not enough on its own. We use two estimates.

* If \(k\le\sqrt L\), then \(y\ll 1/\sqrt L\) by (5) and \(S\ge (\log L)/3\) eventually. Split at \(\log p=L^{1/100}\). Before this point the absolute prime harmonic mass is at most \((\log L)/100+O(1)\) by partial summation from (4) or the prime-number estimate. Beyond the split (4) with \(A=300\) and one integration by parts give \(O(1)\). Thus \(|\phi|\le1/2\) eventually, uniformly in these frequencies.
* If \(k>\sqrt L\), use the primes in \((z,2z]\). Their total m-weight is \(\gg z/\ell\) by the prime estimate. For **any** phase direction, the number of integers in \((z,2z]\) for which \(\tau\log p\) lies within angular distance \(b/\ell\) of the given direction is at most \(C b z/\ell+O(|\tau|+1)\). Indeed the map on the logarithmic interval crosses \(O(|\tau|+1)\) such arcs; the preimage length of each is at most \(4zb/(\ell|\tau|)\), and integer counting costs one more per arc. Since \(m(p)\le2\) and \(L=\sqrt z\), choose a small fixed b so that \(\gg z/\ell\) units of m-weight lie outside. On these primes \(p^{-\sigma}\gg_\epsilon1/z\) and the projection deficit is \(\gg1/\ell^2\). Taking the direction of the entire complex sum proves \(|\phi|\le1-c_\epsilon/(S\ell^3)\). Raising to \(k/2\) beats every fixed negative power of L since \(S\ll \log L\).

In either case the integral is negligible. Above L use the arbitrary-order decay of the Mellin kernel and \(|\phi|\le1\). This proves (10) without a high-frequency PNT for short intervals.

## 4. Summation and the threshold

Substitute (9),(10) into (7). The term \(2^{-k/2}\ell^{O(1)}\) is smaller than any fixed negative power of L by (1), as is the entire signed row after normalization by \(Z^\sigma S^k/k!\). This proves (2). The trivial absolute integral for other j is \(O(\ell^{O(1)})\), whereas for \(k\le j\le2k\) the bound is \(O(w B(\sigma)y)\) by (9),(10). In the ratio of \(S^j/j!\) to \(S^k/k!\) each new factor is at most \(1/n\). Thus for the near tail the ratio is \(O(n^{-h})\) and for \(j>2k\) it is \(O(L^5 n^{-k})=o(n^{-h})\). The omitted cutoff errors are negligible because
\[
 \log(Z^\sigma S^k/k!)\ge L-k\log n\ge (1/2-o(1))L
\]
by \(n\ll L/\ell\) and (1). This proves (3). Repeating (10) with \(k+h\) instead of k in the power of \(\phi\), **at the original \(\sigma\)**, gives \(C_{k+h}/C_k\sim(-1)^h n^{-h}\) for fixed h: the extra \(\phi(wr)^h\to1\) and domination is unchanged.

For the power threshold keep \(T=k\ell/L\) in a compact subset of \((0,1)\). Let u(T) solve
\[
 T=u e^u E_1(u).
\]
The right side increases continuously from zero to one since it is \(\int_0^\infty e^{-v}u/(u+v)\,dv\), with positive derivative. Equations (4),(5) imply \(y\ell=u(T)+O_A(\ell^{-A})\) and \(S=E_1(u(T))+O_A(\ell^{-A})\) for every fixed A. Indeed the saddle equation implies \(T=y\ell e^{y\ell} E_1(y\ell)+O_A(\ell^{-A})\), so that \(y\ell\) is bounded away from zero here. Stirling's formula and (2) give
\[
 \log |C_k|
 =L(1-T/2)+\frac{L}{\ell}\{u(T)+T(1+\log\ell-\log u(T)-u(T))\}
   +O_A(L/\ell^A)
 \tag{12}
\]
for every fixed A, with the ordinary \(O(\log L)\) terms absorbed. The use of exact \(\ell=2\log L\) matters here. In particular \(k\sim t L/\log L\) for fixed \(0<t<1/2\) gives \(Z^{1-t+o(1)}\) with \((-1)^k C_k<0\). At \(k=tL/\log L+O(1)\) the next term has positive leading part \(2tL\log\ell/\ell\), so this population is larger than \(Z^{1-t}\) by an unbounded subpower factor.

For a target \(H Z^{1-\rho}\) with fixed \(H>0\), \(0<\rho<1/2\) in a compact subinterval, take the exact saddle formula (2) in absolute value as a continuous function \(P(k)\), replacing \(k!\) by \(\Gamma(k+1)\). It crosses this target exactly once in any fixed compact T-interval with \(2\rho\) in its interior for large Z. Indeed
\[
 \frac{d}{dk}\log P(k)=-\log n+O(1/k).
\]
To check this, \(y'=(L/k)/(kV)=O(y/k)\), and the derivatives of \(\sigma L+k\log S\) cancel in the y contribution by the defining mean. The logarithmic derivatives in y of \(B,\ |\widehat K_0|,\ V\) are \(O(1/y)\) from (5),(6), the simple kernel zero and the centered third moment. Finally \((\log\Gamma)'(k+1)=\log k+O(1/k)\) by convexity of \(\log\Gamma\) between adjacent integer shifts and its recurrence. Formula (12) on both sides yields existence. At the real crossing \(k_*\), put \(T_*=k_*\ell/L,\ u_\rho=u(2\rho)\). Then
\[
 T_*=2\rho+\frac2\ell
 [u_\rho+2\rho(1+\log\ell-\log u_\rho-u_\rho)]
 +O((\log\ell)^2/\ell^2).
\]
The same expansion is valid for the admissible shell \(\rho=1/2-49/(2J+t_0)\), \(98\le t_0\le102\), for fixed \(J\ge1\). At integer resolution use the **exact** \(P(k)\) crossing instead of rounding this short expansion. Uniform relative error \(o(1)\) in (2) and derivative \(-\ell/2+O(\log\ell)\) imply the comparison with \(H Z^{1-\rho}\) at every such integer except possibly within \(o(1/\ell)\) of the real crossing. The same conclusion holds for the absolute even tail beginning at even k by (3). Beyond the compact interval the aggregate absolute upper tail past a larger fixed fraction of \(L/\ell\) is already below target, by (3) applied at that fraction.

**Scope.** The threshold here prices the large tail in magnitude. Even populations in (1) have negative sign and can be dropped in an upper estimate, but the positive prefix can be much larger than the resulting full sum. This analysis supplies no power-scale estimate of the full signed cancellation. All results are written mathematics. The Night prior search for “local central limit theorem prime” gave no preview and the matrix query localLimit led to a profinite-cohomology definition, which does not supply (10). The relevant reusable prime estimates and kernel facts were checked directly against the linked local arguments. No Lean or board operations were used for this note.

## 5. Approaching the support edge

The same proof extends (2),(3) into the range
\[
 k\ell/L\to1,\qquad d=L/k-\ell\to\infty .
\]
This section covers the approach with d unbounded. The bounded-d analysis is separate. Here \(d=o(\ell)\), the unique saddle has \(y\sim1/d,\ u=y\ell\to\infty,\ u=o(\ell)\). To verify this, apply (4) to centered powers \((\log p-\ell)^j\), preserving the additional factor \(e^{-y\ell}\) in the error by bounding \(e^{-yv}\le e^{-y\ell}\) in the partial summation estimate. For \(0<y\le1,\ u\to\infty\) the corresponding integrals are
\[
 e^{-u}y^{-j}/u\int_0^\infty r^j e^{-r}(1+r/u)^{-1}\,dr
 \sim e^{-u}y^{-j}j!/u .
\]
The errors for each fixed j are \(O_A(e^{-u}\ell^{-A})\), after choosing the prime error exponent large enough. Thus the mean excess over \(\ell\) is asymptotic to \(1/y\); evaluate it at \((1\pm a)/d\) for each small fixed \(a>0\) and use monotonicity. We get \(S\sim e^{-u}/u,\ V\sim1/y^2\), third absolute centered moment \(O(y^{-3})\), and \(w\sim y/\sqrt k\). In particular \(n=k/S=L^{1+o(1)}\).

Retain \(p^{-2\sigma}\) instead of \(p^{-2}\) in (8). Now \(4n z^{-\sigma}\ll y/L=o(1)\) and the weighted correction is \(O(n^2 e^{-2u}/(z\ell))=O(y^2/\ell)=o(1)\), which replaces \(\ell^{-3}\) in (9). The absolute signed prime trace bound is unchanged by the improved error above. Near \(|\tau|\le cy\),
\[
 B(s)=F_0(s)^{-1}(1+o(1))\sim(y+i\tau)/R
\]
uniformly, by the absolutely bounded tail of the Euler logarithm \(O(S+1/z)=o(1)\). Thus the smooth amplitudes have the same central behavior with \(B(\sigma)\sim y/R\) and \(\widehat K_0(\sigma)\sim\kappa y\). The Gaussian calculation now has normalized cubic error \(O(|r|^3/\sqrt k)\). On \(cy\le|\tau|\le1\), the law of \(y(X-\ell)\) can be tested against \(e^{-i(\tau/y)v}\) with error \(o(1)\) uniformly by the improved (4). Its continuous model has density proportional to \(e^{-v}/(1+v/u)\) on \(v>0\), converging in integral norm to \(e^{-v}\). Hence \(|\phi|\le(1+c^2)^{-1/2}+o(1)\) there. On \(1\le|\tau|\le L\) the same integer arc argument as §3 yields deficit \(\gg e^{-u}/(S\ell^3)\gg u/\ell^3\), sufficient. This proves the local limit and the tail estimates, with cutoff error still negligible because \(k\log n=(1/2+o(1))L\). Here (2) gives
\[
 \log|C_k|=L+k(2-\log u-\log k+o(1)).
\]
Indeed \(yL-ku=kdy\sim k\) and \(\log S=-u-\log u+o(1)\).

## 6. A more accurate crossing test

When \(T=k\ell/L\) stays in a fixed compact subinterval of \((0,1)\), one may keep the full small collision correction
\[
 E_*=\prod_{p>z}
 (1+n m(p)p^{-\sigma}+\xi_p p^{-2\sigma})\,
    e^{-n m(p)p^{-\sigma}} .
\]
It is positive and \(1+O(\ell^{-3})\). In this compact range,
\[
 |C_k|=P(k)E_* (1+O(k^{-1/2})).
 \tag{13}
\]
This is a refinement of (2), since the omitted collision correction there is generally larger than the displayed relative error.

Indeed \(S\asymp1,\ n\asymp k,\ y\asymp1/\ell\). On the central interval \(|\tau|\le c y\) take c small enough that \(|\phi|\ge3/4\). Using (8) and the falling factorial estimate \(0\le1-k^{\underline j}/k^j\le j(j-1)/(2k)\) (also for \(j>k\)), one obtains
\[
 \frac{k!D_{0,k}(s)}{S^k\phi^k}=E_0(n/\phi)+O(k^{-1}).
\]
The ratio \(E_0(n/\phi)/E_*\) differs from 1 by \(O(\ell|\tau|)\). For detail \(|\phi-1|\le|\tau|\mathbb E X\ll\ell|\tau|\), and the derivative in v of \(E_0\) on \(|v|\le 2n\) is \(O(1/n)\) by (8) at \(4n\). The derivative in frequency at fixed v costs \(O((1+n^2)\sum_{p>z}(\log p)p^{-2\sigma})\ll \ell\) by differentiating the absolutely convergent local remainders, using Chebyshev. The ratios of the two other amplitudes have error \(O(\ell|\tau|)\) as well. With \(r=\tau/w\), the centered logarithm in §3 differs after multiplication by k from \(-r^2/2\) by \(O(|r|^3/\sqrt k)\). Both exponents have real part \(\le-c'r^2\), hence their exponentials differ by \(O(e^{-c'r^2}|r|^3/\sqrt k)\) by integrating on their joining segment. Integrating the amplitude and exponent errors proves (13), since the noncentral estimates decay faster than any power of L in this compact range.

The derivative of \(\log E_*\) along the real saddle is \(O(1/k)\) by the same derivative estimates and \(n'/n=O(1/k)\). Thus replacing \(P(k)\) by \(P(k)E_*\) in the real crossing test reduces the possible undecided integer to a distance \(O(1/(\ell\sqrt k))\) from that corrected crossing, also for the even tail by (3). The test uses the exact infinite sums and products. It is an analytic localization result, not a rounded numerical decision for a specific shell.
