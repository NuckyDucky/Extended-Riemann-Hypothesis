# A cylinder that grows from its base

**The next angular rate is the radius at which the accumulated minimum error changes from exponential growth to linear growth and then to a bounded limit.** The ratio of successive *increments* measures the next radius on both sides of that transition. Keeping the complex residual also measures its phase. A separate damped fit remains stable when relative measurement precision improves arbitrarily slowly. [Uniform.md](Uniform.md) proves a numerical error bound for all heights \(H\ge153\) under a fixed relative allowance.

## The observation space

Let \(u_j\) be the upper unit-coupling cosine roots, \(a_j=u_j^{-1/2}\), \(z_j=e^{-2i\operatorname{Log}u_j}\), \(w_j=|z_j|=e^{2\arg u_j}\), and \(\lambda_j=\log w_j\). The moduli decrease strictly and exceed one. For \(F(k)=\operatorname{entireCorrection}(1,1/4+ik)\), [MellinRootPeeling](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) gives, at every fixed \(r\),
\[
 F(k)=\sum_{j=0}^{r}a_jz_j^k+O_r((k+2)w_{r+1}^k).
\]
The displayed estimate holds for \(k\ge100\) with the stated source constant, and for \(k\ge0\) with an enlarged constant covering the first hundred values. Everything below through the radius calculation works for a general observation stream \(f\) with
\[
 f(k)=\sum_{j=0}^r a_jz_j^k+o(w_r^k),\qquad a_j\ne0 .
 \tag{1}
\]
In particular one may add any pointwise error \(o(w_r^k)\), including arbitrary alterations at finitely many early samples. In the notation of a damped experiment one may first divide all readings by \(B^k\), \(B>w_0\). This replaces \(z_j,w_j,R\) by \(z_j/B,w_j/B,R/B\) and preserves the following formulas after rescaling. No growth assumption \(w_r>1\) is needed for the abstract theorem.

Fix a base \(K\), for example \(0\) or \(100\). At integer height \(H\) keep all observations \(K,\ldots,H\). For a real radius \(R>0\), integer degree \(r\ge1\) and \(L=H-r\), put
\[
 J_H(R)=\min_{\substack{P\text{ monic}\\\deg P=r}}
 \sum_{k=K}^{L} R^{-2k}|P(E)f(k)|^2,\qquad
 e_H=P_H(E)f(L),
\]
where \(E\) is the forward shift and \(P_H\) is a minimizer. Uniqueness holds for all sufficiently large \(H\) in the proof below. The case \(r=0\) uses \(P_H=1\), so \(J_H\) is the ordinary accumulated weighted energy. There are \(H-r-K+1\) residuals and one additional row at every step. The objective contains every earlier row with unchanged weight. In particular \(J_H\) is nondecreasing.

One geometric interpretation comes directly from Parseval on \(|x|=1/R\). This objective is the squared circle norm of the polynomial with coefficients \(P(E)f(k)\) at degrees \(K\le k\le L\). The series \(\sum_{k\ge0}F(k)x^k\) admits the meromorphic representation
\[
 \sum_{j=0}^r\frac{a_j}{1-z_jx}+\text{a function analytic for }|x|<1/w_{r+1}
\]
by the explicit remainder. A finite initial segment changes the analytic part by a polynomial. The convergence radius in \(x\) is the reciprocal of the growth parameter \(R\). Recovering \(w_r\) after allowing \(r\) zeros in \(P\) corresponds to detecting the first uncancelled pole. Nothing in the estimator requires input nodes or analytic continuation of noisy data.

## The threshold and its phase

Write \(P_*(X)=\prod_{j<r}(X-z_j)\), \(C=a_rP_*(z_r)\ne0\). Then
\[
 \begin{array}{ll}
 R>w_r&J_H(R)\text{ is bounded},\\
 R=w_r&J_H(R)/L\to |C|^2,\\
 R<w_r&J_H(R)\asymp (w_r/R)^{2L}.
 \end{array}
 \tag{2}
\]
There is a sharper statement on the entire interval \(0<R<\sqrt{w_{r-1}w_r}\), including radii **above** \(w_r\). Put \(\alpha_j=R/z_j\), \(\Delta J_H=J_H-J_{H-1}\). Then
\[
 \begin{aligned}
 e_H &\sim C z_r^L
 \prod_{j<r}\left(-\overline{\alpha_j}
 \frac{\alpha_r-\alpha_j}{1-\overline{\alpha_j}\alpha_r}\right),\\
 \Delta J_H &\sim |C|^2(w_r/R)^{2L}
 \prod_{j<r}\left|\frac{\alpha_r-\alpha_j}{1-\overline{\alpha_j}\alpha_r}\right|^2.
 \end{aligned}
 \tag{3}
\]
In particular
\[
 \boxed{\frac{e_H}{e_{H-1}}\longrightarrow z_r,\qquad
 R\sqrt{\frac{\Delta J_H}{\Delta J_{H-1}}}\longrightarrow w_r.}
\]
A degree-one fit therefore reads the second mode, a degree-two fit the third, and so on. In this application \(R=1\) always works. For fixed \(r\), the rotation in [UnitGrid31](../../../../hex-final31/grid/UnitGrid31.lean) recovers \(u_r\) from the complex shift limit. The modulus alone identifies the angle. The phase is also needed for the radius of the cosine root. At the transition \(|\alpha_r|=1\) every fraction in the second product has modulus one.

### Proof by projecting all rows

For \(j<r\), let \(p_j\) be the degree \(<r\) interpolation polynomial with \(p_j(z_i)=\delta_{ij}\) for \(i<r\). The columns \(b_j(k)=p_j(E)f(k)/a_j=z_j^k+O(w_r^k)\) span the space of all lower-order corrections to the monic polynomial. The initial residual is \(b_r(k)=P_*(E)f(k)/C=z_r^k+o(w_r^k)\). The unknown interpolation polynomials are used only for the proof.

Reverse the observed rows into \(d=0,\ldots,L-K\). Pad by zero afterward. Define
\[
 v_{j,L}(d)=R^d b_j(L-d)/z_j^L.
\]
The weighted least-squares residual, after division by \(C(z_r/R)^L\), is the projection of \(v_{r,L}\) perpendicular to the span of \(v_{j,L}\) for \(j<r\). Column rescaling and row reversal preserve this assertion. Its entry at \(d=0\) equals \(e_H/(Cz_r^L)\).

Pointwise \(v_{j,L}(d)\to\alpha_j^d\), and \(|v_{j,L}(d)|\le C_j|\alpha_j|^d\). For \(j<r\) these converge in \(\ell^2\) throughout \(R<\sqrt{w_{r-1}w_r}\). The limiting columns are independent by the Vandermonde determinant. Thus every large design has full rank here. The same rank holds at other radii because all finite row weights are positive. For the right-hand side of the projection equations the products \(\overline{v_{j,L}(d)}v_{r,L}(d)\) have a summable majorant since \(R^2/(w_jw_r)<1\). This argument still works when \(v_{r,L}\) has no limit in \(\ell^2\).

Write \(c_j\) for the limiting projection coefficients. Their normal equations say the rational function
\[
 h(t)=\frac1{1-\alpha_r t}-\sum_{j<r}\frac{c_j}{1-\alpha_j t}
\]
vanishes at each \(\overline{\alpha_j},\ j<r\). Its numerator has degree at most \(r\). Evaluating the numerator at \(1/\alpha_r\) gives
\[
 h(t)=\left(\prod_{j<r}\frac{\alpha_r-\alpha_j}{1-\overline{\alpha_j}\alpha_r}\right)
 \frac{\prod_{j<r}(t-\overline{\alpha_j})}
 {(1-\alpha_r t)\prod_{j<r}(1-\alpha_j t)} .
\]
The first limit in (3) is \(h(0)\), nonzero. For \(R<w_r\), the squared norm of the limiting residual is \(h(\overline{\alpha_r})\), giving the sharper form
\[
 J_H(R)\sim\frac{|C|^2(w_r/R)^{2L}}{1-|\alpha_r|^2}
 \prod_{j<r}\left|\frac{\alpha_r-\alpha_j}{1-\overline{\alpha_j}\alpha_r}\right|^2.
\]

For completeness the single new weighted row has leverage \(\ell_H\), the squared norm of the projection of the coordinate vector at \(d=0\) onto the lower-degree columns. These columns converge, so \(1-\ell_H\to\prod_{j<r}|\alpha_j|^2\). To see the constant, project the vector \((1,0,\ldots)\), the geometric sequence with ratio zero. In the preceding residual norm formula let the target ratio tend to zero with the lower-degree ratios fixed.

The least-squares update gives \(\Delta J_H=R^{-2L}|e_H|^2/(1-\ell_H)\). Indeed if the old residual sum is augmented by a row \(v\) with innovation \(b\) at the old fit, write \(G\) for the old positive definite Gram matrix. The added cost after refitting is the minimum of \(y^*Gy+|b-vy|^2\). Its value is \(|b|^2/(1+vG^{-1}v^*)\), the new residual is \(b/(1+vG^{-1}v^*)\), and the new leverage is \(vG^{-1}v^*/(1+vG^{-1}v^*)\). This proves the formula and the second limit in (3). At \(R=w_r\) summing the increments gives the linear asymptotic. For \(R>w_r\) simply use \(P_*\) as a candidate. This proves (2).

### How strong is the noise hypothesis?

For this estimator the pointwise condition in (1) has real content. For \(r\ge1\) the continuous phase change
\[
 f_\delta(k)=F(k)+a_r z_r^k(e^{ik\delta}-1)
\]
obeys an arbitrarily small but fixed relative budget on the whole stream for sufficiently small \(\delta\ne0\). Indeed \(\inf_{k\ge0}|F(k)|/w_0^k>0\) here. The early values are nonzero in [Direct.json](../../recheck/Direct.json), and after 153 the peeling estimate at index zero gives a positive lower bound from \(|a_0|\) and the angular gap. The relative change is at most a fixed constant times \(|\delta| k(w_r/w_0)^k\), whose supremum is finite. Formula (3) now recovers \(z_r e^{i\delta}\). This disproves exact consistency of the raw increment-phase procedure under a fixed independent relative tolerance. Over a model class allowing arbitrary mode phases these two worlds cannot be distinguished in general. The perturbed node is not asserted to solve the original cosine equation. The argument does not prohibit using additional prior equations.

## Stable recovery at arbitrarily slow precision improvement

There is a way to retain every sample and avoid requiring the final data to resolve every mode relative to the largest one. Choose \(r\ge1\) and real \(\tau<\lambda_{r-1}\), \(\gamma>\lambda_0\). At height \(H\), use relative accuracy \(\epsilon_H\to0\) throughout the prefix, with no prescribed rate, and minimize the same monic defect using denominators
\[
 D_{H,k}=e^{\tau k}+\epsilon_H e^{\gamma(k+r)}
\]
in place of \(R^k\). Every weight is positive. If the allowance improves, the old readings in this statement must satisfy the new accuracy, for example by refining the quadrature. It is not enough to certify only the newly appended datum. Keep fixed \(K\) and put
\[
 Q=\min\!\left(H-r,\left\lfloor\frac{\log(1/\epsilon_H)-\gamma r}{\gamma-\tau}\right\rfloor\right).
\]
If \(\epsilon_H=0\) take \(Q=H-r\). Then \(Q\to\infty\). With
\[
 B_Q=\begin{cases}
 1&\lambda_r<\tau,\\
 \sqrt{Q+1}&\lambda_r=\tau,\\
 e^{(\lambda_r-\tau)Q}&\lambda_r>\tau
 \end{cases}
\]
the fitted node of rank \(j<r\) satisfies
\[
 \boxed{\quad|\widehat z_{H,j}-z_j|=O_r\big(B_Qe^{-(\lambda_j-\tau)Q}\big).\quad}
\]
The hidden constant may also depend on the fixed spectrum, \(K,\tau,\gamma\). All these bounds tend to zero uniformly over the indicated error balls. The relevant height is \(Q\). No sample is dropped there.

To prove this, split the clean stream into the first \(r\) modes and the remainder \(O(w_r^k)\). For each of the \(r+1\) shifts the weighted remainder vector has norm \(O(B_Q)\) through \(Q\) by geometric summation. Above \(Q\) the denominator is at least \(e^{\tau k}e^{(\gamma-\tau)(k-Q-1)}\) if more rows occur, so that tail obeys the same bound since \(\gamma>\lambda_r\). The weighted measurement perturbation is bounded termwise by \(C e^{-(\gamma-\lambda_0)k}\), with bounded square sum. Thus the candidate \(P_*\) costs \(O(B_Q)\) in norm. Any minimizer \(P_H\) does at least as well.

For the fitted polynomial the first \(r\) modes therefore have weighted residual norm \(O(B_Q)(1+\|P_H\|)\) by the triangle inequality. On \(Q-r+1,\ldots,Q\), one has \(D_{H,k}\le2 e^{\tau k}\). Inverting the fixed Vandermonde in the \(r\) distinct \(z_j\) gives
\[
 |P_H(z_j)|\le C B_Q e^{-(\lambda_j-\tau)Q}(1+\|P_H\|).
\]
These last \(r\) rows are used only to prove a lower bound on the whole design. Interpolating the degree \(<r\) difference \(P_H-P_*\) bounds its norm by \(o(1)(1+\|P_H\|)\). Absorb this term to obtain bounded coefficients and \(P_H\to P_*\). The same argument for a lower-degree vector in the nullspace, with zero cost and no constant term in the bound \(C B_Q\|P\|\), forces it to vanish. Finally the simple and separated roots of \(P_*\) persist in disjoint disks. Factoring \(P_H(z_j)\) and bounding the other factors away from zero gives the displayed individual rates. The rotated logarithm is locally Lipschitz at each target, so the decoded roots have the same rates.

The fixed-budget theorem in [Uniform.md](Uniform.md) complements this limit. A fixed \(\epsilon\) keeps \(Q\) bounded and the analytic convergence proof alone gives no small numerical constant.

## A check at the second mode

[Sweep.py](Sweep.py) uses degree one and all heights 0 through \(H\), forming a complex linear regression through the origin. It computes \(\Delta J\) from the newest residual and the leverage, then checks overlap with the positive-sum difference. The critical row uses the reference angle as a diagnostic. Every other radius was set directly. The reference \(w_1\) is about \(2.2664619407976\), and \(\log w_1\) is about \(0.8182199991985\). At \(H=153\) we find

| \(\log R\) | \(J_H\) | \(\Delta J_H\) | \(R\sqrt{\Delta J_H/\Delta J_{H-1}}\) |
|---:|---:|---:|---:|
| 0 | \(8.208\cdot10^{107}\) | \(6.610\cdot10^{107}\) | 2.2664619407975 |
| 0.6 | \(3.445\cdot10^{29}\) | \(1.218\cdot10^{29}\) | 2.2664619407975 |
| 0.8 | 17239.7483 | 618.685839 | 2.2664619407976 |
| critical | 393.395987 | 2.474346168782 | 2.2664619407976 |
| 0.9 | 29.1634196 | \(4.202\cdot10^{-11}\) | 2.2664619407976 |
| 1.0 | 18.4675919 | \(2.740\cdot10^{-24}\) | 2.2665030711823 |

The predicted critical limiting increment is \(2.4743461687831\). The final row is closer to the upper validity edge \((\lambda_0+\lambda_1)/2\approx1.03809\), with visibly slower convergence. The raw phase quotient at \(\log R=0.9\) has second-root error about \(6.41\cdot10^{-13}\) on these clean inputs and a much larger stress upper bound \(3.55\cdot10^{-9}\). The degree-ten regularized result uses a different estimator. [260 digits](Sweep260.json) and [360 digits](Sweep360.json) agree on the displayed quantities. The only difference in the two saved sets of sweep rows is one unlisted stress upper bound at \(\log R=0,\ H=153\). Both runs bound it by \(1.677\cdot10^{-8}\).

## Prior checks

The research engine was consulted using the start guide, the current 4.37 preflight from this session and the registered hex-final31 project. The first loaded discovery bridge from SuperZeta.MellinFilter31.finite_error led to read_upper and the positive-real-part theorem upper_re_pos, supporting nonzero modes and the argument branch. It relies on the earlier mode filter and does not give the energy asymptotic here. The full audit at revision 324c65656d4d reached 59,117 declarations, required path found, zero missing names and the standard graph axioms, with a back-edge warning. The structural, history and equivalence checks and Night prior for relative_error_bound pointed to the earlier fixed-rank decomposition in SuperZeta.MellinRootPeeling at erh437 revision d5ae7949103f. No absence or novelty conclusion follows from the other searches. These proofs are written arguments and interval checks. No new Lean build or independent import replay was made.
