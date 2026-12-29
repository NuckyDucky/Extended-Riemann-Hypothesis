# Independent arithmetic check and exact scope of the quarter test

**The hypotheses.** Use natural logs. Take \(0<\delta\) fixed, \(U\ge0,\ V=(1+\delta)U,\ H=V-U\). The estimates of [AffineProbe](AffineProbe.md) and [OneBit](OneBit.md) apply as soon as \(H\ge1\), \(32HV e^{-U/2}\le1/2\), and \(q\) is a prime at least \(8H\sqrt V e^{V/4}\). For the asymptotic sample count choose the least such prime. For the original area use \(g(u)=e^{-u/2}\sum_{e^u/2\le p<e^u}c_p\) and integrate \(\max(g,0)\) over the window. The atom is \(-16\log p\) on the upper split within the base, \(+8\log p\) on the remaining base split, and zero elsewhere. This is the [Lean definition](../../../../liu-cylinder/LiuFrequency.lean#L12). No prime powers beyond the primes themselves occur in this test.

The [bounded average](AffineProbe.md#the-list-and-the-test) has exponent \(-1/2\) on \(1+Z\), with \(Z\) the mean of \(H g_+\) along a list. Its inverse **square** lies between \((1+A)/72\) and \(2(1+A)\). For all \(B\ge1\), compare the signed \(H g\) strictly below \(B(1+k_i)\) at each point. Equality fails. If \(P_B\) is the fraction passing every comparison then \(P_B\ge1-(1+A)/B\) and \(P_B^2(1+A)\le144B\). Tests of the cofinal criterion take each \(0<\kappa<1/2\) before the width \(\delta\), then arbitrarily large starts \(U\), with \(B=e^{\kappa U}\) and the passing fraction at least \(e^{-\kappa U}\). The exponent in the list size uses \(V/4\), while the cap and fraction use \(U\).

## A short example on prime sites

This is an artificial assignment in the allowed alphabet. Put \(X=1024,\ U=\log X,\ V=\log(2X)\). Use the positive mark at \(1031,1033,1039,1049,1051,1061\), the negative mark at \(1063,1069,1087\), and zero everywhere else. While \(x=e^u\) runs from 1024 to 2048 the lower endpoint never deletes a marked prime. Let \(T_i\) be the product of the first \(i\) marked primes with exponents \(1\) on positives and \(-2\) on negatives. Integer multiplication verifies \(T_1,\ldots,T_8>1\), and
\[
T_9=1294398862104002783/1525741740590037721<1.
\]
Thus the positive support is exactly \(1031<x\le1087\). If \(p_i\) are the nine sites in order, the exact area is
\[
16\sum_{i=1}^8\log T_i\,(p_i^{-1/2}-p_{i+1}^{-1/2})\simeq0.28055761.
\]
The \(3^2\)-point log grid misses the whole interval, since \(1087^9<2\cdot1024^9\). Every three-point affine list has zero positive reading. In the \(5^2\)-point grid 15 of 25 lists miss. In the \(127^2\)-point grid none miss and numerically \(G^{-2}\simeq1.28040755\). This toy window illustrates the phenomenon. It is outside the stated late-window sufficient conditions.

[QuarterCase.py](QuarterCase.py) checks primality by trial division, prefix signs by integer products and endpoint membership by comparing integer powers. Only the area, means and inverse-square values are floating illustrations. See the output.

## Cross-check on the asymptotic obstruction

I rechecked the sign of the pulse and the scale in [AffineLimits](AffineLimits.md) using the integer product description. On each selected band the marked product first increases and then returns to at most one. Its final log overshoot is bounded by twice the log of the last prime. The shell sees that product divided by its lower-boundary counterpart. A crossing of the lower boundary can reintroduce the pulse with negative sign, which is why both \(I_X\) and \(2I_X\) are excluded in the small-reading estimate. On the growing positive half no earlier pulse can enter from below, since the selected bands start at powers of four. With \(m\gg X^{1-\gamma}/\log X\), the area contribution is bounded below by a constant times \(m^2\log X/X^{3/2}\), giving exponent \(1/2-2\gamma>0\). A list of length \(e^{\beta V}\) misses with high probability when \(\beta(1+\delta)<\gamma<1/4\), subject to the finite mesh correction \(O((1+H)/q)\) for the affine family. This example tests only what the support and coefficient alphabet imply.
