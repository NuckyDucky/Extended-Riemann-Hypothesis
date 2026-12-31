# Recovering a cosine root through unknown analytic calibration

**A surviving pole identifies its original root even if earlier poles have vanished. Its radius already suffices.** The phase gives a second reconstruction with a simple error bound. The inverse square of an uncalibrated jump generally gives the wrong root. These are written consequences of the unit-coupling geometry, with interval checks below.

## What the two jumps measure

Use the continuation \(H\) in [Cylinder](Cylinder.md). For the first-quadrant roots put \(q_j=\exp(2i\operatorname{Log}u_j)\), \(p_j=|q_j|\), \(c_j=u_j^{-1/2}\). Locally the singular term is \(c_j/(1-q/q_j)\). Let \(A,B\) be fixed holomorphic functions on the open unit disk and observe \(K=AH+B\). This is multiplication of generating functions, hence convolution of coefficients. It is distinct from an arbitrary gain on each measured height.

The singular coefficient becomes \(d_j=A(q_j)c_j\) because \((A(q)-A(q_j))/(1-q/q_j)\) is regular. The pole is removable precisely when \(A(q_j)=0\). For an integer \(l\ge0\) the inner circle mean of \(q^l K\) minus the outer one is
\[
 J_l=\sum_{s<p_j<t}q_j^l d_j,\qquad 0<s<t<1,
\]
provided neither boundary contains a pole. This follows by integrating \(q^{l-1}K\) around the annulus. The ordinary residue at a surviving pole is \(-q_jd_j\). The fixed analytic contribution cancels, including the constant at zero for \(l=0\). The factor \(q^l\) includes the radius to the power \(l\).

For one surviving pole, \(J_1/J_0=q_j\) and \(J_0/J_1=1/q_j\) exactly. One must still decode this number. Two or more poles can cancel in either moment because their complex weights are unrestricted. With a known number \(m\) of distinct visible poles, the first \(2m\) moments recover their nodes via the monic recurrence. Its Hankel matrix factors as \(V\operatorname{diag}(d_j)V^{\mathsf T}\) with invertible Vandermonde \(V\). Two moments alone have no such guarantee. The same \(A\) on both moments and a common meromorphic observation across radii are essential.

## The rank is recoverable from the radius alone

Write \(u=x+iy\), \(y>0\), \(\phi=-\tfrac12\log p=\arg u\). The [zero-based level](../../../grand-rh-publish/lean/SuperZeta/UnitSpectrum.lean#L18) and [quartet coordinates](../../../grand-rh-publish/lean/SuperZeta/QuartetRadius.lean#L15) give
\[
 \psi=\arccos(-y/\sinh y),\qquad
 x=\cosh y\sin\psi=\pi(j+1)+\pi/2-\psi.
\]
Since \(0<y/\sinh y<1\), the [horizontal strip](../../../grand-rh-publish/lean/SuperZeta/QuarterLine/QuartetShiftBounds.lean#L27) is strict here:
\[
 \pi(j+1/2)<x<\pi(j+1),\qquad j=\lfloor x/\pi\rfloor .
\]
Every such \(y\) exceeds \(5/4\). Otherwise \(\cosh y<2\) and \(y/\sinh y\ge(5/4)/\sinh(5/4)>3/4\), giving \(x<\sqrt7/2<\pi/2\). The needed numerical inequalities follow from \(3<e^{5/4}<7/2\) by the exponential series.

Now solve just one increasing real equation, without an index,
\[
 \boxed{g(y)=\frac{\cosh y}{y}\sqrt{1-(y/\sinh y)^2}=\cot\phi,\qquad
 u=y(\cot\phi+i).}
\]
On \([5/4,\infty)\), \(y\tanh y>1\) makes the first factor strictly increasing. The second also increases since \(y/\sinh y\) decreases. The product tends to infinity. The prior [slope argument](../../../grand-rh-publish/lean/SuperZeta/MellinRootPeeling.lean#L54) proves the corresponding ordering on the actual upper-root range. Here the inverse is used to reconstruct the coordinates. Existence assumes a genuine surviving quartet radius. A generic radius need not produce a cosine root.

The inverse is locally Lipschitz at every fixed pole. For example, on any compact angle interval around the target within the inverse domain, \(|dy/d\phi|=\csc^2\phi/g'(y)\). Differentiating \(u=y(\cot\phi+i)\) bounds \(|du/d\phi|\) by \(\csc^3\phi/g'(y)+y\csc^2\phi\). One can also propagate an interval of radii by monotone inversion. Certify a label when the resulting real coordinate enclosure stays in one strip. There is no uniform resolution over all ranks.

## Recovering the phase without supplying the index

Alternatively let \(L>0\) be the unique positive solution \(\sinh(L\sin\phi)=L\). The ratio of the left side to \(L\) increases strictly from \(\sin\phi<1\) to infinity. For \(s=|u|>\pi/2\) the identity \(|\cos u|^2=\cos^2x+\sinh^2 y=s^2\) gives \(\sqrt{s^2-1}\le\sinh y\le s\). Thus \(\sinh(2y)\ge2s\sqrt{s^2-1}>2s\), so \(L/2<s\le L\). With \(C=2i\log L\),
\[
 \boxed{u=\exp\left(\frac{\operatorname{Log}(e^C/q_j)-C}{-2i}\right).}
\]
The pre-log argument has principal angle \(2\log(L/s)\in[0,2\log2)\), safely away from the cut. Even when \(L\) is recomputed from an approximate node \(t\), its change cancels exactly on the same branch. The decoded ratio to the true root is \(\exp(-i\operatorname{Log}(t/q_j)/2)\).

If the two jump errors are at most \(a,b\) respectively, \(a<|d_j|\), then \(t=\widehat J_1/\widehat J_0\) satisfies
\[
 |t/q_j-1|\le \eta=\frac{a+b/p_j}{|d_j|-a}.
\]
When \(\eta<1\) put \(D=-\log(1-\eta)\). On the same branch the root's relative error is at most \(e^{D/2}-1\). A sufficient branch condition for adaptive centering is \(2|\log(\widehat L/L)|+D<\pi-2\log2\) with both centers defined. This happens eventually at fixed rank. Small \(|A(q_j)|\) makes the ratio sensitive. The radial reconstruction remains a separate check.

## What the full prefix can recover

Order the surviving poles by modulus, writing them as \(t_0,t_1,\ldots\) in this paragraph only. Fix degree \(r\) and assume at least \(r+1\) survivors. The measured Taylor coefficients are the first \(r+1\) geometric modes with nonzero amplitudes \(d_j\), plus \(O(s^{-k})\) for any fixed \(|t_r|<s<1\) before the next surviving radius. Subtract those rational terms and use Cauchy's bound on that circle. Therefore [the full-prefix proof, §§3 and 6](review/CausalReview.md) applies at fitting radius 1 with the visible nodes. The fitted pole error at slot \(l<r\) is \(O((|t_l|/|t_r|)^M)\). Both decoders above have that upper rate at fixed rank. The fit needs no amplitude or earlier root. If there are exactly \(r\) survivors one may replace \(|t_r|\) by any fixed \(s\) strictly between the last surviving radius and one in the upper bound. Extra fitted slots beyond the survivors may be spurious. A slot number alone counts visible predecessors. The strict strip recovers the original level.

At a surviving pole the uncalibrated inverse-square jump converges to \(u_j/A(q_j)^2\). The [combined correction](Combined.py) therefore retains its exponential cancellation guarantee when \(A(q_j)^2=1\). Otherwise its logarithm multiplies a bounded nonzero calibration discrepancy by a coefficient of size \(1/(4M)\). With the principal logarithm defined, the blend is still consistent, but generically has error of order \(1/M\) in place of the phase's exponential rate. A ratio on the negative-real cut also needs a branch convention. This is a fixed calibration statement. A switched gain or independent coefficientwise relative errors need not satisfy it.

## Exactly which poles can disappear

A polynomial can erase any prescribed finite set. Even all poles can disappear for an unrestricted disk-holomorphic multiplier. For example \(\prod_{j\ge0}E_{j+1}(q/q_j)\), where \(E_m(z)=(1-z)\exp(\sum_{k=1}^m z^k/k)\), converges locally by the geometric tail of the logarithm series, equals one at zero and vanishes at every \(q_j\). Missing poles have no jump to measure. Also any finite coefficient prefix can be mimicked using an additive polynomial, so no uniform finite certification over unrestricted \(A,B\) follows.

For a **bounded, nonzero** holomorphic \(A\), Jensen's formula after removing any zero at zero gives \(\sum_{A(q_j)=0}(1-p_j)<\infty\). In fact \(x\sim\pi j\), \(\sinh y\le\sqrt{x^2+y^2}\le x+y\) implies \(y=O(\log x)\), and \(\sinh^2 y=x^2+y^2-\cos^2x\) gives \(y\sim\log j\). Consequently \(1-p_j\sim2\log j/(\pi j)\). Only \(o(N/\log N)\) of the first \(N\) poles can vanish, by bounding the tail of the convergent sum below by its number of deletions times \(1-p_N\). In every angular arc there are arbitrarily large blocks of length proportional to their starting index since \(\arg q_j=2\log(\pi(j+1))+o(1)\) modulo \(2\pi\). Survivors still accumulate at every boundary point, precluding meromorphic continuation through any boundary arc. A nonzero multiplier extending holomorphically past the closed disk can erase only finitely many poles.

## Independent interval checks

The [reproducible calibration script](radial-test/Radial.py) adapts the [ascending-order fit](review/Independent.py) on the [saved real-axis coefficient enclosures](data/All.json). The [640-digit run](radial-test/Run640.json) and [760-digit run](radial-test/Run760.json) passed the [cross-check](radial-test/Checked.json) on all six cases. See [rerun instructions](radial-test/README.md) and [the verifier](radial-test/Check.py). For \(A(q)=a_0+a_1 q\), \(B=e^q\), each input was \(a_0F(k)+a_1F(k-1)+1/k!\), with \(F(-1)=0\). The fit used all heights through \(M\), degree six, fitting radius one. I retained the inverse-defect and direct denominator Rouché tests, and bisected both scalar inverse equations on \([1.25,12]\) to width below \(10^{-96}\). The second calibration uses the [first-root bracketing method](../../../hex-final31/GridBalls.py) only to construct the deliberate cancellation. Both leading poles were labeled from their real strips before selecting the original second root. The table gives approximate absolute errors against the [second-root reference](../quadrature/Errors.json).

| Calibration | M | Fitted slot | Recovered index | Radius only | Adaptive phase | Naive blend |
|---|---:|---:|---:|---:|---:|---:|
| \(2+iq\) | 203 | 1 | 1 | \(3.58\cdot10^{-42}\) | \(2.55\cdot10^{-42}\) | 0.01317 |
| \(2+iq\) | 320 | 1 | 1 | \(7.42\cdot10^{-66}\) | \(2.04\cdot10^{-66}\) | 0.00835 |
| \(1-q/q_0\) | 203 | 0 | 1 | \(1.56\cdot10^{-45}\) | \(1.28\cdot10^{-45}\) | 0.01914 |
| \(1-q/q_0\) | 320 | 0 | 1 | \(9.04\cdot10^{-71}\) | \(2.32\cdot10^{-71}\) | 0.01213 |

The naive jump errors at 320 were about 5.24 and 7.73. The calibration models are constructed tests. This note adds no Lean theorem. The existing [joined statement](join/Join31.lean) concerns the original germ, and the [grid decoder](../../../hex-final31/grid/UnitGrid31.lean) uses a supplied level in its phase center.

