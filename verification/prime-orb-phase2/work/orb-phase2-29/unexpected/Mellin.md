# A polynomial prime cutoff for pair and quaternion readings

**Written results.** Fix a field of degree \(d=r_1+2r_2\) and absolute discriminant \(\mathfrak D\). One polynomial from the signature, discriminant and Euler data through
\[
 X_H=\left\lceil\sqrt{\mathfrak D}\,(4H)^{d/2}\right\rceil
\]
gives the following approximations for all sufficiently large integers \(H\). The polynomial replaces the completion before logarithmic differentiation. The weights and order of operations change. Simply shortening the original sharp prime sum would not justify the following errors.

| Target | \(H\) | Absolute error against the full infinite reading |
|---|---:|---:|
| [PairGap](../../../../liu-cylinder/research/hankel/PairGap.md#L17) at \(n\) | \(n\) | \(o((15/16)^n)\) |
| Same pair recurrence | \(2\lceil n^{1/5}\rceil\) | \(\le (1+4b^2)^n e^{-H}\) |
| [Rotation](../../../../liu-cylinder/research/hankel/Rotation.md#L24) at \(T\) | \(\lceil4T\rceil\) | \(\le e^{-3T}\) for the squared norm |

Here \(b=\sup|\Im z|\) among lifted sites. In row two the relative error is \(O_K(e^{-H})\). Both pair schedules retain the actual leading constant, exponential base and eventual strict direction of the original readings. The second schedule costs \(O_K(n^{d/10})\) in prime cutoff, in particular \(O_K(n^{3/5})\) in degree six. The quaternion schedule takes \(O_K(T^{d/2})\) and retains the limiting rate in Rotation. The two source growth parameters have different definitions.

No schedule uses a zero location. This does not bound either arithmetic reading on an unbounded sequence. No earlier numerical range is reassigned to these approximations.

## 1. Paired Mellin integral

Use the analytic data underlying [Rotation (8)](../../../../liu-cylinder/research/hankel/Rotation.md#L75), [the squared spectrum](../../../../liu-cylinder/research/hankel/Spectrum.md#L33) and [the centered completion](../../../../liu-cylinder/research/hankel/MovingBoxes.md#L37). Put
\[
 Q=\sqrt{\mathfrak D}\,\pi^{-d/2}2^{-r_2},\quad
 \Gamma_K(u)=\Gamma(u/2)^{r_1}\Gamma(u)^{r_2},\quad
 \Xi(u)=u(u-1)Q^u\Gamma_K(u)\zeta_K(u)=D((u-1/2)^2).
\]
The project [gamma convention](../../../../liu-cylinder/research/hankel/SquareFreshSeries.lean#L14) has an extra constant \(2^{r_2}\) and [factorD](../../../../liu-cylinder/research/hankel/SquareDeterminant.lean#L30) uses the opposite clearing sign. These constants cancel in logarithmic derivatives. We use the entire, order-at-most-one completion symmetric under \(u\mapsto1-u\), its zeros in the critical strip, the absolutely convergent Euler product on the right and the paired product in \(x=(u-1/2)^2\). \(D'\) differentiates in \(x\).

For \(|x|\le H^2\),
\[
 D(x)=\frac1{2\pi i}\int_{\Re u=2H}
        \Xi(u)\frac{2u-1}{(u-1/2)^2-x}\,du. \tag{1}
\]
Insert \(e^{\varepsilon((u-1/2)^2-x)}\) and close between \(2H\) and \(1-2H\). The horizontal integrals vanish by the order bound. The residues sum to \(2D(x)\), including at zero where the kernel becomes \(2/(u-1/2)\). The oriented vertical integrals coincide by reflection. Let \(\varepsilon\downarrow0\) by dominated convergence on the right line. This requires no value of the residue at the pole of the uncompleted series.

Write \(\zeta_K(u)=\sum_{m\ge1}A_m m^{-u}\) on the right. Compute \(A_m\) through \(X_H\) by multiplying the local Euler factors with larger indices discarded. Equivalently the log coefficients are the usual prime-power log weights divided by the log of the power, followed by exponentiation under Dirichlet convolution. This requires the separate prime-power data. Use these terms in (1), giving \(D_H^*(x)\). Then
\[
 \sup_{|x|\le H^2}|D_H^*(x)-D(x)|
 \le\exp\{-(d\log(4\pi)+o(1))H\}. \tag{2}
\]
Indeed the Dirichlet tail is bounded by \(X_H^{2-2H}\zeta_K(2)\). The rational factor times \(u(u-1)\) costs \(O(H+|\Im u|)\). For \(y>0\), the gamma integral and four steps of the recurrence give
\[
 |\Gamma(y+it)|\le\Gamma(y)\min(1,(y+3)^4/|t|^4).
\]
Use this decay on one factor and the real bounds on the rest. The integral costs only a fixed power of \(H\) times \(\Gamma(H)^{r_1}\Gamma(2H)^{r_2}\). Now \(\Gamma(j)\le j^j\) and
\[
 (Q/X_H)^{2H} H^{Hr_1}(2H)^{2Hr_2}\le (4\pi)^{-dH}.
\]

### A finite version with rational coefficients

Expand \(D_H^*(H^2 y)\) at zero through index \(H^2\). In (1) substitute the finite series and replace the kernel for coefficient \(j\) by
\[
 (2u-1)\,H^{2j}/(u-1/2)^{2j+2}.
\]
For \(|y|\le1\) the omitted tail costs \(\exp(-\Omega(H^2))\), since \(|H/(u-1/2)|^2\le1/3\) eventually and the absolute integral before that power is \(\exp(O_K(H\log H))\). Take \(u=2H+ik/H,\ |k|\le H^3\) in each coefficient and sum with weight \(1/(2\pi H)\). Take real parts and approximate each sum within \(2^{-H^2}\) by a dyadic. Call this polynomial evaluated at \(y=x/H^2\) the function \(P_H(x)\).

As a function of the vertical parameter \(t\), each integrand is analytic on \(|\Im t|\le H/4\), with bound
\[
 \exp(O_K(H\log H)-\pi d|\Re t|/8).
\]
The geometric ratio there is still below one. For the gamma decay rotate the integration ray by \(\mathop{\mathrm{sgn}}\nolimits(\tau)\pi/4\) in \(\Gamma(v+i\tau)\), \(v>0\), giving \(\Gamma(v)2^{v/2} e^{-\pi|\tau|/4}\) as an upper bound. Periodize the integrand with period \(1/H\). Its Fourier coefficients divided by \(H\) are the integrals against \(e^{-2\pi i kHt}\). Shifting to the appropriate parallel line bounds the nonzero ones after division by \(H\) by \(\exp(O_K(H\log H)-\pi |k|H^2/2)\). Absolute convergence at zero proves the infinite trapezoidal estimate. The discarded nodes cost \(\exp(-\Omega_K(H^2))\) by the same decay. Thus (2) holds for \(P_H\) too. Use exact operations on the rounded coefficients for the finite recurrences. This is a precision prescription without an assertion of optimal numerical cost. At early indices where a denominator vanishes assign the result zero. The estimates eventually exclude such failures.

## 2. Protecting the logarithmic derivative

For each fixed \(C>0\), uniformly when \(|x|\le H^2/2\) and \(s=1/2+\sqrt x\) has distance at least \(H^{-C}\) from every zero of \(\Xi\),
\[
 |D(x)|\ge e^{-\pi dH/4-o_K(H)},\qquad
 \left|\frac{P_H'}{P_H}(x)-\frac{D'}D(x)\right|\le e^{-1.65H}. \tag{3}
\]
Both square roots have the same distance by symmetry. We give details since an absolute estimate on the completion alone need not control its log derivative.

For \(\sigma=\Re s\ge2\) the Euler product bounds the inverse zeta factor by \(\zeta_K(2)\). In a bounded right strip, the usual gamma bound on a vertical line gives \(\log |\Gamma_K(\sigma+it)|=-\pi d|t|/4+O_K(\log(2+|t|))\) for \(2\le\sigma\le4\). For larger \(\sigma\), shift by steps of two via the recurrence. The gain per step grows at least as a constant times \(\sigma^d\), absorbing even \(Q^2<1\) after finitely many steps. Reflection handles \(\sigma\le-1\).

For \(-1\le\sigma\le2\), compare horizontally with \(2+it\). The paired product gives
\[
 \Re(\Xi'/\Xi)(2+it)=
 \sum_{\rho=\beta+i\gamma}\frac{2-\beta}{(2-\beta)^2+(t-\gamma)^2}
 =O_K(\log(2+|t|)).
\]
The last bound follows from the logarithmic derivative of the explicit factors, the vertical digamma estimate and absolute convergence on that line. In particular the number of zeros within unit ordinate distance, with repetition, is \(O_K(\log(2+|t|))\). In the product ratio each such zero loses at most \(O_C(\log H)\) in log modulus by the distance assumption. Every more distant one loses at most a constant times \(1/(1+(t-\gamma)^2)\), whose sum is bounded by the displayed formula. The paired product justifies this comparison of moduli without a residual real linear term. This proves the first bound, including near multiple zeros.

The same lower bound holds on a circle of radius \(H^{-2C-4}\) in the \(x\)-plane, since one of the square roots moves by at most the square root of the radius, and the zero set reflects. Use (2) there and inside. Apply Cauchy's estimate to the small analytic branch of \(\log(1+(P_H-D)/D)\). The exponent \(d(\log(4\pi)-\pi/4)>1.74\) allows all polynomial factors and gives (3).

## 3. The pair recurrence

Use \(a=9/4,\ p(\lambda)=(1-a\lambda)(1-2\lambda)^2\). In [PairGap (1)](../../../../liu-cylinder/research/hankel/PairGap.md#L17) replace \(c_l\) by
\[
 [u^l]\frac{P_H'}{P_H}(a-u)-2^{-l-1}.
\]
The pole correction agrees with [the cleared determinant](../../../../liu-cylinder/research/hankel/Leading.md#L29) and disappears under the stencil \(p\). Apply the [nilpotent recurrence](../../../../liu-cylinder/research/hankel/PairGapRecurrence.lean#L10) to obtain \(G_{n,H}\).

Recall the sites \(\pm z_\rho\) with \(z_\rho^2=(1-a/(a-(\rho-1/2)^2))/64\), including any massless center. All satisfy \(|z|\le1/8\) by [disk_facts](../../../../liu-cylinder/research/hankel/PairGapNodes.lean#L48). Noncentral weights are nonzero and equal sites add by [the orbit formulas](../../../../liu-cylinder/research/hankel/PairGapOrbit.lean#L24).

Put \(\delta=H^{-2}\). Take the positively oriented boundary \(C_H\) of
\[
 |\Re z|\le1/8+\delta,\qquad |\Im z|\le\sqrt{b^2+\delta^2}.
\]
This rectangle is for the proof alone. On or outside it put
\[
 u(z)=\frac{a}{1-64z^2},\quad x(z)=a-u(z),\quad
 E(u)=\left(\frac{P_H'}{P_H}-\frac{D'}D\right)(a-u).
\]

The distance to each pole \(\pm1/8\) is at least \(\delta\), and the larger distance is at least \(1/8\). Thus \(|u|\le a/(8\delta)\), giving \(|x|\le H^2/2\) eventually. The distance to each site is \(\gg\delta^2\), since the vertical clearance is \(\delta^2/(\sqrt{b^2+\delta^2}+b)\). Further,
\[
 |x(z)-(\rho-1/2)^2|=
 \frac{144\,|z-z_\rho|\,|z+z_\rho|}
 {|1-64z^2|\,|1-64z_\rho^2|}.
\]
For \(|z|\le1\) this is \(\gg\delta^4\), and for larger \(|z|\) it is bounded below by a positive constant. Factoring the difference of squares for \(|\rho-1/2|\le2H\) and using the triangle inequality for larger ordinates proves the distance assumption in (3), for instance with \(C=11\). Hence \(E(u(z))\) is analytic on the whole exterior including infinity and bounded by \(e^{-1.65H}\).

The even moment errors are represented by one complex measure on \(C_H\),
\[
 b_{j,H}-b_j=\int z^{2j}\,d\nu_H(z),\qquad
 d\nu_H=-\frac1{4\pi i}E(u(z))\,p(1/u(z))\,\frac{u'(z)}{u(z)}\,dz .
 \tag{4}
\]
Indeed Cauchy's coefficient integral on a small \(u\)-circle has factors \(p(1/u)((1-a/u)/64)^j\,du/u\). On a large positive \(z\)-circle the image winds twice clockwise near zero. This gives the signed half factor and exterior analyticity permits deformation to \(C_H\). The measure is even by substitution \(z\mapsto-z\). Its variation is at most \(e^{-1.55H}\) eventually since \(p(1/u)\) stays bounded and \(u'/u=O(H^2)\) there.

Write \(B=1+4b^2\) and \(M\) for the variation of the true lift. For either two contour points or a contour point and a true site,
\[
 |1-(z-w)^2|\le 1+(\Im(z-w))^2\le B+4H^{-4}
\]
by [kernel_sq](../../../../liu-cylinder/research/hankel/PairGapGeometry.lean#L16) and the small rectangle dimensions. Expanding the two measures in the [full reading](../../../../liu-cylinder/research/hankel/PairGap.md#L98) gives
\[
 |G_{n,H}-G_n^\infty|
 \le(2M+1)B^n\exp(-1.55H+4n/H^4). \tag{5}
\]
For \(H\ge2n^{1/5}\), \(4n/H^4\le H/8\). This proves the first two errors since \(B\le17/16\). The exponent \(1/5\) balances the squared vertical clearance cost \(n/H^4\) against an analytic error exponent proportional to \(H\). We make no optimality claim.

For \(b>0\) the positive normalized limit in [PairGap (6)](../../../../liu-cylinder/research/hankel/PairGap.md#L109) immediately gives the same leading coefficient and successive ratio \(B>1\). At \(b=0\) the limit is positive too. To retain the strict direction here we improve the geometric decrement estimate.

### The real decrement is at least of order \((\log n)^2/n^{3/2}\)

Assume \(b=0\), so the sites come from \(v=\rho-1/2=i\gamma\), including multiplicities. The paired product and the real logarithmic derivative as in [RotationMean (8)](../../../../liu-cylinder/research/hankel/RotationMean.md#L105) give
\[
 F(Y)=\sum_\gamma\frac{Y}{Y^2+\gamma^2}=(d/2)\log Y+O_K(1).
\]
Indeed evaluate \(\Xi'/\Xi\) at \(1/2+Y\), using the real digamma asymptotic and the absolutely convergent Euler derivative. Terms with \(|\gamma|\le Y/10\) contribute at most \(F(Y/10)/5\), and those with \(|\gamma|\ge10Y\) at most \(F(10Y)/5\) by direct comparison. Thus the intervening band contains \(\gg_K Y\log Y\) ordinates with repetition.

Apply this to \(Y=n^{1/4}\) and \(1000Y\). In both bands the mass per occurrence at the positive lift is \(\asymp Y^{-2}\), since \(\lambda=(9/4+\gamma^2)^{-1}\) and the mass equals \(\lambda p(\lambda)/4\). Between bands the difference of positive lifts is \(\asymp Y^{-2}\) by the gap in the two \(\lambda\)-intervals and the nonzero derivative of \(\sqrt{1-a\lambda}/8\) at zero. Hence every cross pair has squared distance \(q\asymp1/n\), with \(q(1-q)^n\gg1/n\). All remaining real terms in the decrement are nonnegative. Multiplying the two total masses proves
\[
 G_n^\infty-G_{n+1}^\infty\gg_K n^{-3/2}(\log n)^2. \tag{6}
\]
This dominates the two consecutive errors in (5) and those of the original dyadic recurrence by [PairGap (8)](../../../../liu-cylinder/research/hankel/PairGap.md#L119). It also permits removal of the explicit zero-frequency addition in [GapSquares B](GapSquares.md#L125) for these arithmetic spectra. An arbitrary real atomic array need not have these two bands.

## 4. Quaternion rotation at the original exponent

Take exactly the [Rotation construction](../../../../liu-cylinder/research/hankel/Rotation.md#L24), writing \(R=\sqrt T/2,\ k=\lfloor R^4\rfloor\) to avoid a clash with the field degree. Put \(H=\lceil4T\rceil\) and
\[
 a_l^*=[Z^l]\frac{P_H'}{P_H}(R^2(1-Z)),\qquad
 \ell^*(X^l)=a_l^*,\qquad
 U^*_{2j}=\sqrt{\binom{2k}{2j}}\,\ell^*(X^{k-j}(1-X)^j).
\]
Odd positions vanish. Compute the squared norm by squaring out the binomial weights. Equivalently use [the scalar rotations in (5)](../../../../liu-cylinder/research/hankel/Rotation.md#L46), since the identity holds on any real list. The full vector \(U_\infty\) uses \(D'/D\) at the same argument, already including the pole correction.

In the \(v\)-plane integrate counterclockwise around \(\Re v\ge1,\ |v|\le H/2\). This encloses \(R\) alone of \(\pm R\), and the log derivative difference \(L(v^2)=(P_H'/P_H-D'/D)(v^2)\) is analytic throughout by (3). Substitution \(Z=1-v^2/R^2\) in Cauchy gives the coefficient difference as the integral with measure
\[
 \frac1{2\pi i}L(v^2)\frac{-2v\,dv}{R^2-v^2}
\]
against \(X^l\) at \(X=R^2/(R^2-v^2)\). Its variation is \(\mathop{\mathrm{poly}}\nolimits(H)e^{-1.65H}\) or smaller, since on the chord \(|R^2-v^2|\ge R^2-1\), and on the arc it is at least \(H^2/4-R^2\). The norm of the vector inserted before integration is bounded by
\[
 (|X|+|1-X|)^k
 =\left(\frac{R^2+|v|^2}{|R^2-v^2|}\right)^k
\]
by the binomial theorem. On the chord the ratio is at most \((R^2+1)/(R^2-1)\) by squaring. On the arc it is at most \((H^2/4+R^2)/(H^2/4-R^2)\). Thus the log norm is at most \(4k/R^2\le T\) on the chord and \(16kR^2/H^2\le T/64\) on the arc eventually. This gives \(\|U^*-U_\infty\|\le e^{-5T}\) eventually. By [Rotation (7)–(10)](../../../../liu-cylinder/research/hankel/Rotation.md#L67), \(\|U_\infty\|\le e^{T/8}\) eventually, proving the asserted squared-norm error.

The original finite vector differs from \(U_\infty\) by \(O_K(T^{-1/2})\) in norm by [Rotation (13)](../../../../liu-cylinder/research/hankel/Rotation.md#L126). Since \(r\mapsto\log(1+r^2)\) is 1-Lipschitz on the positive half-line, the two finite logarithmic readings have the same rate after division by \(T\). The exponential absolute estimate here is against the completed vector. It does not compare the two raw squared norms to exponential accuracy.

## 5. A nonlinear approximation with only a polylogarithmic cutoff

There is a second use of the same polynomial if one allows root isolation of a rational polynomial, beyond the unchanged recurrence. For every fixed spectrum above the following rule gives **relative error tending to zero against the original stage \(n\)**, including its leading constant, and preserves the eventual strict direction. It uses prime data through \(O_K((\log n)^{d/2})\). In the real case no estimate of the smaller difference from the diagonal limit is claimed. The nonreal rule still uses the original exponent \(n\).

Take \(j=\lfloor\log_2 n\rfloor,\ H=4(j+1)\). Form \(P_H\) as in §1 and inspect its roots \(x_i\) inside \(|x_i|\le H^2/4\), with multiplicity. For \(a=9/4\) put
\[
 h(x)=\frac18\left|\Im\sqrt{1-\frac{a}{a-x}}\right|.
\]
Let \(h_*\) be the largest value at the inspected roots, or zero for the empty set. At undefined early steps return zero. All comparisons can use real algebraic arithmetic on the rounded polynomial.

* If \(h_*\le1/H\), put \(\theta=n/2^j-1\) and output
\[
 (1-\theta)G_{j^5,H}+\theta G_{(j+1)^5,H}.
\]
* Otherwise retain the inspected roots with \(h(x_i)\ge h_*-1/H\). Join roots within \(1/H\) in the \(x\)-plane and take connected components. For each component let \(r\) be its size with multiplicity, \(y\) the arithmetic mean of its roots and \(\lambda=(a-y)^{-1}\). Output
\[
 \widehat A\,\widehat B^n,\qquad
 \widehat A=\tfrac12\sum_{\rm components}|r\lambda p(\lambda)|^2,
 \qquad \widehat B=1+4\max_{\rm components}h(y)^2.
\]
The coefficient \(1/2\) arises because a squared zero of multiplicity \(r\) has total moment mass \(r\lambda p(\lambda)\), split equally between its two signs. See [powers](../../../../liu-cylinder/research/hankel/SquareSpectrum.lean#L23) and [the multiplicity conversion](../../../../liu-cylinder/research/hankel/SquareOriginalZeros.lean#L112).

**Proof.** By the nonvanishing assertion implicit in (3), every inspected root lies within \(O(H^{-10})\) of a true squared zero, applying (3) with \(C=12\) and squaring. On all these sites \(|a-x|\) stays bounded below, since it is at least two for the true sites. Thus \(h\) changes by \(O(H^{-5})\), using the square-root estimate up to sign. Conversely around each fixed isolated true squared zero, a sufficiently small fixed circle contains exactly its multiplicity in roots of \(P_H\) for large \(H\), by (2) and Rouché. Each such root approaches that site with the same \(O(H^{-10})\) bound.

For \(b=0\) the first rule eventually applies. By (5) it differs by \(O_K(e^{-H})\) from the same interpolation of the full readings, since \(H\ge2(j+1)\). The ideal interpolation has a decrement of at least \(2^{-j}(G_{j^5}^\infty-G_{j^5+1}^\infty)\) at every step, including across the last step to \(2^{j+1}\). This dominates both errors by (6). Both the output and the original stage \(n\) tend to the same strictly positive diagonal limit.

For \(b>0\) only finitely many true squared sites have \(h(x)\ge b/2\) since \(h\to0\) at infinity. The gap between the top level and all lower levels makes the second rule eventually select exactly the clusters of the top sites. Distinct such sites have a fixed positive separation. The centroid step avoids losing precision at multiple roots. Around one site \(x_0\) take the fixed small circle \(C\) used above. The argument principle and (3) give
\[
 r(y-x_0)=\frac1{2\pi i}\oint_C x\left(\frac{P_H'}{P_H}-\frac{D'}D\right)(x)\,dx
 = O_K(e^{-1.65H}).
\]
On these finitely many sites \(h\) is locally Lipschitz since the lifted imaginary height is positive. Consequently both the leading coefficient and the base have error \(O_K(e^{-1.65H})\). All other pairs have modulus bounded by some \(B'<B\). Indeed at least one lower-height site gives a uniform gap by the imaginary-part bound, while among the finite top sites equality occurs only for conjugate pairs. With \(A=\sum_{|\Im z|=b}|m_z|^2>0\) over merged lifts,
\[
 G_n^\infty=A B^n+O_K((B')^n),\qquad
 \widehat A\widehat B^n/G_n^\infty
 =1+O_K(n e^{-1.65H}+(B'/B)^n).
\]
Thus the relative error is \(O_K(n^{-8})\) for \(b>0\) and successive ratios tend to \(B>1\). The exponentially small difference from the original finite reading is harmless in both cases. There is no finite-index guarantee that the classification already agrees with the infinite spectrum. The shift to a polylogarithmic cutoff spends nonlinear postprocessing and permits a slower approach to the limit on the real side.

## 6. Smaller constants via the shifted line

The independent reviewer observed a useful improvement with no change to the polynomial algorithm. To estimate (2) only, move the exact finite-series integral from \(2H\) to \(2J\) with \(J=\lfloor4\pi H\rfloor\). No kernel poles are crossed for \(|x|\le H^2\). The gamma bound of §1 justifies the shift for fixed \(H\). Use (1) on that line as well. Keep \(X_H\) fixed. The tail bound with Stirling's formula now has logarithm at most
\[
 dJ(\log(J/(4\pi H))-1)+O_K(\log H)=-4\pi dH+O_K(\log H).
\]
All errors of the original quadrature on the line \(2H\) remain \(\exp(-\Omega_K(H^2))\). Thus the exponent \(1.65\) in (3) can be replaced by \(11\), and \(1.55\) in (5) by \(10.9\). The following smaller schedules give the same error guarantees as the initial table, interpreting the second bound at the newly chosen \(H\).

* \(H=\lceil n/64\rceil\) for the absolute pair approximation, since \(10.9/64>\log(17/15)\).
* \(H=\lceil n^{1/5}\rceil\) for the relative pair approximation, since \(4n/H^4\le4H\).
* \(H=\lceil T/2\rceil\) for quaternion rotation, since the arc and chord log norms are both at most \(T\) eventually, and \(11/2-1-1/8>3\). Here the intermediate vector error is bounded by \(\mathop{\mathrm{poly}}\nolimits(H)e^{-4.5T}\), which suffices for the stated squared norm.

## 7. Checks and status

[Mellin.py](Mellin.py) tests the finite trapezoidal prescription over the rational field \(A_m=1\) at 80 decimal places. It compares values at \(x=0,-2,9/4\) and a log derivative at \(9/4\) against independent zeta evaluations. The log shows maximum sampled value discrepancy below \(3\cdot10^{-39}\) at \(H=13\). It also compares consecutive approximations to the pair reading at 32 and the rotation at 9. This is a numerical diagnostic without interval certification. The proofs above are written and no Lean build was run.

The existing joint replay pin is Lean 4.37.0 at d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb. The joint library and cylinder check entries below matched by file identity and SHA256. MCP erh437 occurrences 2572401 and 2560201 give the gamma and squared determinant conventions. [GapSquares](GapSquares.md#evidence-and-scope) records the recurrence receipts and bounded audit limitations.

| Existing module | SHA256 |
|---|---|
| SquareFreshSeries | 508d408e72e99b3b5560a78839d3431040aaebc12a17ccf232d302a170d74012 |
| SquareDeterminant | d1cf4e352a7311310b3adcf6c64fc7db09a8b7e13046123a400c98c3395699fe |
| SquareSpectrum | d3028224c83fb765dc13030ea2c81cf5de0f624795333d27c98e175b7a121a72 |
| SquareEuler | 584babd26af183cbe0f046ffd84c98ddc5dedce9af41382e29d236eca8035eec |
