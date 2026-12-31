# Inferring a missing cosine root from two surviving ones

A fixed two-term mixing rule can erase one of the Super Zeta poles. If two others survive in separate bands, their two pairs of circle averages determine the rule and its zero. This identifies the missing cosine root **even when its own jump is exactly zero**. The test also distinguishes an ordinary zero of the filter that happens to have the right radius.

## What goes into the calculation

Use the unit-coupling Mellin data \(F(k)\) of [the growing cylinder](Cylinder.md), indexed from zero. A concrete example of the observation model is
\[
 Y_k=\alpha F(k)+\beta F(k-1)+b_k,\qquad F(-1)=0.
\]
The two weights are fixed and unknown. A finite number of the \(b_k\) can be arbitrarily large. More generally let \(B(q)=\sum b_k q^k\) be analytic throughout \(|q|<1\). In generating functions the observed continuation is \(Y=A H+B\), where \(A(q)=\alpha+\beta q\) and \(H\) is the original continuation. The first step also works for any \(A\) analytic in the open disk. The hypothesis specifies only the germ of a meromorphic observation at zero, so changing its values at isolated exceptional points leaves the conclusion unchanged.

For the positive-quadrant roots \(u_j\) put
\[
 q_j=e^{2i\operatorname{Log}u_j},\qquad c_j=u_j^{-1/2}.
\]
The \(q_j\) are distinct. Their moduli increase to one. For inner and outer radii \(s<t\) off the pole levels, use the same observation twice,
\[
 J_0=M_s(Y)-M_t(Y),\qquad J_1=M_s(qY)-M_t(qY).
\]
Here \(M\) is angular average. Multiplication by \(q\) shifts the coefficient list by one, placing zero at the front. This uses no extra measurement.

## The two cancellations

The mean value theorem sends the analytic background to \(B(0)\) on both circles. For a single term \(A(q)c_j/(1-q/q_j)\) the mean is \(c_j A(0)\) inside the pole radius. Outside it, the identity
\[
 \frac{1}{1-q/q_j}=1-\frac{q}{q-q_j}
\]
and Cauchy's mean value formula give \(c_j(A(0)-A(q_j))\). The inner-minus-outer jump is \(c_j A(q_j)\). The [weighted proof](calibration/Calibration31.lean) justifies the analytic remainder, integrability and passage to any continuation with that germ.

Write \(d_j=c_j A(q_j)\). The [band calculation](measurement/Measurement31.lean) gives
\[
 J_0=\sum_{s<|q_j|<t}d_j,\qquad
 J_1=\sum_{s<|q_j|<t}q_jd_j.
\]
If exactly one term in the band is nonzero,
\[
 \boxed{q_j=J_1/J_0}.
\]
Any number of erased sites can lie in the same band. A nonzero \(J_0\) alone cannot certify that there is just one survivor. The [general review](CalibrationReview.md) treats several sites and the conditioning of the ratio.

## Recovering the original label

The [radial inverse](radial/Radial31.lean) accepts just \(|q_j|\). Set \(\phi=-\frac12\log|q_j|\). At \(u=x+iy\), the positive-quadrant geometry gives the increasing scalar equation
\[
 \frac{\cosh y}{y}\sqrt{1-(y/\sinh y)^2}=\cot\phi,\qquad
 u=y\cot\phi+iy,\qquad y\ge9/5.
\]
The inverse is [continuous on its range](radial/RadialContinuous31.lean). The strip \(\pi(j+1/2)<x<\pi(j+1)\) gives the original index \(\lfloor x/\pi\rfloor\) even when earlier sites have vanished. This last strip calculation is in [the written review](CalibrationReview.md). Lean uses a mathematical inverse defined by choice. The numerical implementation bisects the increasing equation.

The same two jumps now give \(A(q_j)=J_0\sqrt{u_j}\) on the principal branch. The three estimator definitions have been [checked separately for hidden inputs](graph-check/Calibration.log). The indexed root list, pole list and ideal data do not enter them. They take the observation and the two radii. Establishing that a given band has just one surviving pole is a separate condition.

## Recovering a cancelled pole

Take two distinct surviving sites \(v,w\) with recovered filter values \(a_v,a_w\). If \(A\) is affine,
\[
 \widehat A(q)=\frac{(w-q)a_v+(q-v)a_w}{w-v}=A(q).
\]
For a nonconstant affine rule its only possible erased site is
\[
 q_*=-\frac{\widehat A(0)}{\widehat A(1)-\widehat A(0)} .
\]
Evaluation at 1 is evaluation of a line already recovered, so no observation at the unit circle is required. If an erasure occurred, \(q_*\) is that site. The root comes from applying the same radial inverse to \(|q_*|\).

There is an exact way to tell whether an erasure occurred at all. Let \(z\) be the radial candidate. Require
\[
 \Re z\ge0,\qquad\Im z>0,\qquad \cos^2 z=z^2,\qquad q_*=\exp(2i\operatorname{Log}z).
\]
These four conditions hold exactly when \(q_*=q_j\) for some \(j\). The converse uses the determinant-root classification and strict level ordering. The last condition is indispensable. For \(q_*=-q_j\), the radial candidate is exactly \(u_j\), so even a perfect cosine residual passes. The predicted and actual points differ by \(2|q_j|\). See [genuine_iff, false_twin and missing_recovery](lost/Lost31.lean).

If \(A\) is constant nonzero it erases no pole. If \(A\) vanishes identically there are no surviving bands. If the form of \(A\) is unrestricted, two samples cannot identify it. The [bounded analytic case](Bounded.md) gives a different uniqueness result from the complete sequence of surviving jumps. It includes a sharp interpolation error at zero for fixed exact nodes.

## Finite tests

The [full audit for missing_recovery](../../matrix/missing-signal-audit.json) reaches 59,470 declarations, with all five required paths found and zero missing dependencies. The [opposite-point control](../../matrix/missing-twin-audit.json) and [site test](../../matrix/missing-site-audit.json) also passed. [Lost31](../../index/modules/Lost31.md) records the source and shared Lean 4.37.0 evidence.

The exact calculation uses the continued infinite germ. For a finite check we used every height from 0 through the endpoint, fitted a degree-ten rational denominator and took jumps by its residues. The input measurements come from [real-axis Mellin quadrature](data/Report.md). We mixed the heights with \(A(q)=(2+i)(1-q/q_*)\) and added \(10^6((k+1)+i(1-k))\) at \(k=0,1,5,11\). The program generating the test needs \(q_*\). The [estimator](reverse-test/Blind.py) takes just the resulting list, uses the first two fitted poles in order of modulus and supplies no root number or pole locations.

| Omitted signal | Recovered survivor labels, one-based | Absolute root error through 203 | Absolute root error through 320 |
|---|---|---:|---:|
| First | 2 and 3 | \(2.22\,10^{-33}\) | \(2.44\,10^{-53}\) |
| Second | 1 and 3 | \(6.41\,10^{-34}\) | \(3.96\,10^{-54}\) |
| Third | 1 and 2 | \(3.43\,10^{-51}\) | \(1.57\,10^{-80}\) |

The table rounds the [independently checked distances](reverse-test/Checked.json). With false candidates \(-q_0,-q_2\), the discrepancy in the complex site was about \(0.56846,1.06906\) respectively despite the small cosine residuals. See [the test record](reverse-test/Report.md). In a separate [gain and lag test](calibration-test/Report.md), the two recovered coefficients were within \(2.2\,10^{-78}\) of their injected values. The [independent radial trial](radial-test/README.md) used a different degree and an infinite analytic background.

These are high-precision checks on deliberately constructed data. A tiny finite residual alone cannot certify exact equality. Arbitrary analytic backgrounds have no uniform finite recovery guarantee since a polynomial can alter any finite prefix. The exact theorem uses the same fixed filter and background through the entire growing sequence.
