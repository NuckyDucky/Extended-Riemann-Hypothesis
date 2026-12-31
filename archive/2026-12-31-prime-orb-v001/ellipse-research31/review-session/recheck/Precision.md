# Exactly when height helps the second root

Private research note · 31 December 2026

**For the stated integer-grid estimator and complex relative radius \(10^{-40}\), the unique best start for the second root is 143 if only the last reading is uncertain and 141 if all four can be uncertain.** The criterion is the largest possible absolute error in the recovered complex root. We allow all integers \(N\ge0\). These are results of a written argument with rigorous interval calculations. The exact dependence on the last observation is also [checked in Lean](../last-tag/LastTag31.lean). [Independent review](Referee.md) · [Full review of the attached reply](../second-read/Review.md).

## 1. The information carried by the last sample

We use the [original decoder](../../../hex-final31/grid/UnitGrid31.lean), with zero-based index \(n\), \(F(k)=\operatorname{entireCorrection}(1,1/4+ik)\), \(H_r(N)=\det[F(N+i+j)]_{0\le i,j<r}\), and \(H_0=1\). Its input to the rotated logarithm is formed from
\[
 Z=\frac{H_{n+1}(N+1)H_n(N)}{H_{n+1}(N)H_n(N+1)}.
\]
Changing only sample \(N+2n+1\) by \(\eta\) changes the lower right corner of just the first determinant. Its cofactor is \(H_n(N+1)\), giving
\[
 Z_{\rm changed}-Z=\eta\,\frac{H_n(N)}{H_{n+1}(N)},\qquad
 \frac{Z_{\rm changed}-Z}{Z}=\eta\,\frac{H_n(N+1)}{H_{n+1}(N+1)} .
\]
Use nonzero denominators in these formulas. All four determinants are eventually nonzero for the unmodified data. Lean proves the exact arbitrary-sequence update and uniqueness of the change needed to produce any raw target ratio in each sufficiently late window. The target claim alone places no bound on the allowed error.

For the second root write \(x,y,z,t=F(N),\ldots,F(N+3)\). Then
\[
 Z=\frac{x}{xz-y^2}\left(t-\frac{z^2}{y}\right),
 \qquad \frac{\Delta Z}{Z}=\frac{\eta}{t-z^2/y}.
\]
Three perfect readings give the extrapolation \(z^2/y\) exactly. A single exponential would agree with it. What remains after subtraction is sensitive to the smaller mode. At height 200 the residual has magnitude only \(3.63581001584\cdot10^{-39}|t|\).

| Start | Absolute gain \(\lvert\Delta Z/\eta\rvert\) | Maximal \(\lvert\Delta Z/Z\rvert\) for \(\lvert\eta\rvert\le10^{-40}\lvert t\rvert\) | Clean root error |
|---:|---:|---:|---:|
| 100 | \(4.6633\cdot10^{-37}\) | \(2.1944\cdot10^{-21}\) | \(1.3750\cdot10^{-8}\) |
| 143 | \(2.4474\cdot10^{-52}\) | \(3.5767\cdot10^{-13}\) | \(3.5929\cdot10^{-12}\) |
| 200 | \(1.3610\cdot10^{-72}\) | \(0.0275041874\) | \(6.3985\cdot10^{-17}\) |
| 208 | \(1.9546\cdot10^{-75}\) | \(0.9273549692\) | \(1.3788\cdot10^{-17}\) |
| 209 | \(8.6241\cdot10^{-76}\) | \(1.4395504897\) | \(1.1381\cdot10^{-17}\) |

Values rounded from [the independent Mellin samples](Shift220.json). At 200 one admissible perturbation moves the decoded root by \(0.08921103724\). At 209 the last sample alone can set \(Z=0\). With exact values throughout, the clean estimates converge. A fixed absolute last-sample error also has vanishing effect. If an entire earlier exact window is available, it is possible to omit the suspect sample. No conclusion here requires an estimator to use it.

## 2. A sharp sensitivity threshold at any fixed index

Put \(z_j=\exp(-2i\operatorname{Log}u_j)\), \(w_j=|z_j|=\exp(2\arg u_j)\), \(a_j=|u_j|^{-1/2}\), \(M_j(T)=u_j^{-1/2}z_j^T\) at integer \(T\). The [normalized Hankel limit](../../../hex-final31/hankel/RawHankel31.lean) gives
\[
 H_r(N)\sim \prod_{j<r}M_j(N)\prod_{j<k<r}(z_k-z_j)^2 .
\]
For large \(N\) the maximum relative shift change from the last sample alone, for complex relative radius \(\epsilon_N\), is
\[
 \epsilon_N\frac{|F(N+2n+1)|\,|H_n(N+1)|}{|H_{n+1}(N+1)|}
 = (K_n+o(1))\epsilon_N(w_0/w_n)^N,
 \qquad K_n=\frac{a_0w_0^{2n+1}}{a_nw_n\prod_{j<n}|z_n-z_j|^2}>0.
\]
For absolute allowance \(\tau_N\) the raw shift change has size
\((1+o(1))\tau_N/(a_nw_n^N\prod_{j<n}|z_n-z_j|^2)\). At index one, each unit increase in height costs about 0.190981 relative decimal digits while suppressing a fixed absolute error by about 0.355348 decimal digits.

For this fixed-index decoder the necessary and sufficient criterion for uniform convergence over independent complex relative disks on all tags is
\[
 \boxed{\epsilon_N(w_0/w_n)^N\longrightarrow0.}
\]
Necessity already holds for last-only errors. A subsequence failing the criterion permits a fixed small displacement of the ratio away from its correct limit. The local derivative of the decoder at \(z_n\) is \(u_n/(-2iz_n)\ne0\). The displaced limit can be chosen within a neighborhood of injectivity. These are per-window error statements. They also give a subsequence of disjoint bad windows if consistent errors on a single stream are desired and the tolerances are imposed on those windows.

For sufficiency, at block size \(r=n,n+1\) and start \(m=N,N+1\), use \(V_{ij}=z_j^i\) and \(D_{jj}=M_j(m)\). The first \(r\) modes give \(VDV^\mathsf T\). The remaining entries are \(O_n(w_r^N)\) by peeling at index \(r\). The added entries are \(O_n(\epsilon_N w_0^N)\). The inverse leading block has norm \(O_n(w_{r-1}^{-N})\). Expanding the relative determinant around the identity and using the nonzero limiting rotation margin proves the bound
\[
 O_n\!\left((w_{n+1}/w_n)^N+
 \mathbf1_{n>0}(w_n/w_{n-1})^N+\epsilon_N(w_0/w_n)^N\right)
\]
for both ratio error and decoded-root error. Omit the middle term at zero. Empty determinants are exact. Bounds obtained here apply to the specified ratio and to additive complex errors within the stated disks. Structured measurement errors can behave differently.

## 3. A finite bound for every rank

[Precision.py](Precision.py) implements the following argument. For a block of size \(r>0\) normalize by congruence with \(D^{-1/2}V^{-1}\). The leading block becomes the identity. Write \(Y\) for the normalized error. The rows of \(V^{-1}\) are the coefficients of the Lagrange polynomials
\[
 P_i(z)=\prod_{j<r,\ j\ne i}\frac{z-z_j}{z_i-z_j},\quad
 L_i(w)=\prod_{j<r,\ j\ne i}\frac{w+w_j}{|z_i-z_j|}.
\]
Choose \(R\ge r-1\) and \(m\ge100\). The entrywise absolute error is bounded by a real positive semidefinite matrix \(B\) with nonnegative entries. Build it from outer products \(v v^\mathsf T\) as follows.

* For each \(k=r,\ldots,R\) add \(|M_k(m)|v v^\mathsf T\) with \(v_i=|P_i(z_k)|/\sqrt{|D_{ii}|}\).
* For the tail add \(A v v^\mathsf T\) with \(v_i=L_i(w_{R+1})/\sqrt{|D_{ii}|}\) and \(A=(100+3(R+1))(m+2r)w_{R+1}^m\). This is [relative_error_bound](../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) after taking absolute values. The factor \(T+2\) never exceeds \(m+2r\).
* For input uncertainty add \(\epsilon\) times the same tail term and the terms for every \(0\le k\le R\) using \(L_i(w_k)\) in place of \(|P_i(z_k)|\). The coefficients are bounded absolutely here because the error can vary with each tag.

Write \(t=\operatorname{tr}B\). Then \(\|Y\|_2\le t\) and \(|\operatorname{tr}Y^j|\le\operatorname{tr}B^j\le t^j\). If \(t<1\), the convergent logarithm series gives a continuous log determinant with magnitude at most \(-\log(1-t)\). Sum these four bounds as \(D_*\), taking zero for a size-zero block. For \(D_*<\pi-2\) the phase-margin theorem keeps the correct branch. The absolute root error is bounded by \(|u_n|\operatorname{expm1}(D_*/2)\).

| Root number | Start | Relative budget | Previous sufficient bound | New sufficient bound |
|---:|---:|---:|---:|---:|
| 1 | 100 | \(10^{-16}\) | \(10^{-13}\) | \(3.08\cdot10^{-16}\) |
| 2 | 100 | \(10^{-40}\) | \(10^{-1}\) | \(3.42\cdot10^{-8}\) |
| 2 | 200 | \(10^{-40}\) | Inconclusive | \(0.638\) |
| 2 | 200 | \(10^{-80}\) | \(10^{-9}\) | \(1.60\cdot10^{-16}\) |
| 3 | 400 | \(10^{-160}\) | \(10^{-10}\) | \(6.27\cdot10^{-19}\) |
| 4 | 600 | \(10^{-320}\) | \(10^{-8}\) | \(1.25\cdot10^{-18}\) |
| 5 | 800 | \(10^{-320}\) | \(10^{-6}\) | \(1.25\cdot10^{-17}\) |

The calculation uses \(R=5\), bracketing one more root to bound the remainder. It uses roots to certify performance. It supplies no roots to the estimator. [200-digit run](Precision200.json) · [320-digit run](Precision320.json) · [Original runs reproduced at 640](Balls640.json) and [960 digits](Balls960.json).

## 4. Exact objective for the second root

For each \(N\) define the risk as the supremum of \(|\widehat u_1-u_1|\) over the permitted complex perturbations. A singular or undefined estimate counts as failure. We consider either four independent disks \(|e_j|\le\epsilon=10^{-40}\) acting by \(F(N+j)\mapsto F(N+j)(1+e_j)\), or the same disk with \(e_0=e_1=e_2=0\). Repeated appearances of a tag use the same error.

For \((x,y,z,t)\) as before put
\[
 a=\frac{xz}{xz-y^2},\quad b=\frac{yt}{yt-z^2},
 \quad g=(1-a,\ b+2a-3,\ 2-2b-a,\ b).
\]
For a block with multiplier \(h=a\) or \(b\), its determinant divided by its clean value is
\(h(1+e_j)(1+e_{j+2})+(1-h)(1+e_{j+1})^2\).
Thus the first change of \(\log Z\) is \(g\cdot e\). Set \(E_h=|h|+|1-h|\), \(B_h=(2\epsilon+\epsilon^2)E_h\),
\[
 L=\epsilon\sum_i|g_i|,\quad
 Q=\epsilon^2\sum_h E_h+\sum_h\frac{B_h^2}{2(1-B_h)}+\frac{\epsilon^2}{1-\epsilon}.
\]
If \(B_h<1\), the determinant logarithm series bounds the nonlinear error by \(Q\). The last term covers \(x/y\). The sum \(\sum_h\arcsin B_h+2\arcsin\epsilon\) must be below the measured distance to the logarithm cut. For last-only errors use \(L=|b|\epsilon<1\), \(Q=L^2/[2(1-L)]\) and \(\arcsin L\) instead.

Let \(Y\) be the clean decoded value and \(D=(L+Q)/2\). The linear response fills a disk of radius \(|Y|L/2\) by independent choice of complex phases. The exponential Taylor remainder gives the rigorous two-sided enclosure
\[
 \left|{\rm risk}(N)-\left(|Y-u_1|+|Y|L/2\right)\right|
 \le |Y|\left(Q+D^2e^D\right)/2 .
\]
This step makes comparison of actual worst cases possible. Minimizing the looser upper bound in section 3 alone selects 142 on the sampled range.

## 5. Every starting integer through 150

[Direct.py](Direct.py) computes all 154 complex readings at \(T=0,\ldots,153\) by real-axis quadrature, with no spectral input. The [continuation identity](../../../../L37/revision-work/lean/SuperZeta/MellinContinuation.lean#L215) applies since \(\Re s=1/4<1\). The [change of variable](../../../../L37/revision-work/lean/SuperZeta/Reference.lean#L172) gives
\[
 F(T)=\frac{2s\sin(\pi s)}{\pi}\int_{\mathbb R}
 e^{-2sy}\log\left(1+\frac{e^{2y}}{\cosh^2(e^y)}\right)\,dy .
\]
For completeness let \(v=e^{y+i\phi}\) with \(|\phi|\le1/4\). From \(|\cosh v|^2=\sinh^2(\Re v)+\cos^2(\Im v)\) we get
\[
 |\cosh v|^2\ge 1+\cos(1/2)|v|^2+\cos^4(1/4)|v|^4/3>\tfrac32|v|^2 .
\]
This uses \(\sinh^2 x\ge x^2+x^4/3\), \(\sin^2 x\le x^2\) and the arithmetic-geometric mean. Hence the logarithm is analytic in the strip and bounded by \(3\min(e^{2y},2/3)\). The integral of the absolute value on either boundary is at most \(8e^{T/2}\). Shifting the Fourier integral to the strip edges bounds its value at frequency \(\xi\) by \(8e^{T/2-|\xi|/4}\). Summing the nonzero aliases by Poisson summation at mesh \(1/m\) gives a trapezoid error at most \(16 e^{T/2}/(e^{\pi m/2}-1)\). The decay just obtained and absolute summability justify the periodization.

Truncate to \([-A,B]\) at grid endpoints. The omitted samples are bounded by the integrals of decreasing majorants in each outward direction. The left error is at most \(2e^{-3A/2}/3\), using \(\log(1+x)\le x\). The right error is at most \((2e^B+1)e^{-2e^B}\), using \(4x^2e^{-2x}\) with \(x=e^y\ge1\). Apply the prefactor to the entire error enclosure. The [direct grid](Direct.json) uses \(m=351,A=315,B=6\) and 224 decimal working digits. All sample relative radii are below \(10^{-60}\). Overlapping independent grids agree. The validation roots enter after all clean estimates have been computed.

[Optimal.py](Optimal.py) checks all cut margins and determinant inequalities of section 4 for every \(0\le N\le150\). The optimum's risk upper endpoint is below the lower endpoint for every competitor. These bounds include nonlinear error. Displayed enclosures are rounded outward.

| Allowed input uncertainty | Best tags | Risk at best start | Next best tags | Risk there |
|---|---|---:|---|---:|
| Only last | 143–146 | \([4.73703958,4.73703960]10^{-12}\) | 144–147 | \([4.74171950,4.74171952]10^{-12}\) |
| All four | 141–144 | \([7.89506547,7.89506548]10^{-12}\) | 140–143 | \([8.07759401,8.07759403]10^{-12}\) |

## 6. The remaining infinite range

Let \(m=N+1\ge152\), \(\rho=w_1/w_0<1\), \(g=2(\arg u_1-\arg u_2)>0\) and
\[
 e_1=106\sqrt{|u_1|}\,154e^{-152g},\qquad
 B=(1+e_1)\sqrt{|u_0|/|u_1|}\,\rho^{152}.
\]
The remainder bound at index one and \(154g>1\) show
\(|F(m+j)/M_0(m+j)-1|\le B\rho^j\) for \(j\ge0\). Indeed \((T+2)e^{-gT}\) decreases throughout this range. Expanding the determinant and dividing by the product at its ends gives
\[
 \left|1-\frac{F(m+1)^2}{F(m)F(m+2)}\right|
 \le \frac{(1+\rho)^2B+2\rho^2B^2}{(1-B)(1-\rho^2B)}
 <1.753\cdot10^{-29}.
\]
The left side is exactly the relative last-tag change needed to zero the shifted determinant. Thus the permitted last disk can move \(Z\) to either \((1+r)Z\) or \((1-r)Z\), \(r=4\cdot10^{-12}\), at every regular start in this range. Both factors are positive, so the rotated arguments stay on the same ray. Either the clean error exceeds \(10^{-11}\) or \(|Y|>6\), since \(|u_1|>6.3\). In the latter case the two results are separated by
\[
 2|Y|\sin\!\left(\frac14\log\frac{1+r}{1-r}\right)>2\cdot10^{-11}.
\]
At least one error exceeds \(10^{-11}\). This excludes **every** later start in both models.

[240-digit risk comparisons](Optimal240.json) · [320-digit comparisons](Optimal320.json). These interval results use flint 0.9.0 and the existing root and remainder theorems. They do not claim optimality across other estimators, sample counts, spacings, tolerances or error distributions.

## 7. When a denominator can disappear

For \(xy\ne0\), a multiplicative error radius \(\epsilon<1\) on each of \(x,y,z\), with \(z\ne0\), can zero \(xz-y^2\) precisely when
\[
 \epsilon\ge\frac{\min_\pm|\sqrt{xz}\pm y|}{\sqrt{|xz|}+|y|}.
\]
Indeed the principal log of the disk \(|w-1|\le\epsilon\) is convex. For \(w=e^{p+iq}\) and \(s=\sqrt{1-\epsilon^2}\) its description is \(s\cosh(p-\log s)\le\cos q\), \(|q|<\pi/2\). Convexity follows directly. The principal geometric mean of the two outside multipliers therefore ranges over exactly the same disk. The two disks centered at a chosen square root of \(xz\) and at \(y\), with radii proportional to their moduli, must intersect for some choice of sign. This gives the displayed formula. For numerator-only cancellation the unused first tag can always avoid the one singular denominator choice.

[ShiftAudit.py](ShiftAudit.py) uses the independent grids and this exact formula. On the checked range at \(10^{-40}\), coordinated input errors first permit a zero numerator at 206 and denominator at 207. With three exact earlier readings the ratio first reaches zero at 209. [Referee checks of thresholds](Referee.md) · [Direct comparison at 220](Shift220.json) and [300 digits](Shift300.json). A deliberately chosen error within its disk is an admissible worst case. No random noise law has been assumed.
