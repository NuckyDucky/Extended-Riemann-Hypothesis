# A finite cosine test for StrictSigned

Written reduction with [exact algebra tests](Transfer.py). No new Lean compilation or estimate on the distribution of primes. Sources are the [prime scale](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L36), [band](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean#L22) and [signed target](../../phase-signed29/PhaseSigned29.lean#L225).

## Signed measure

Fix an integer \(q>1\) and any admissible parameters. At a regular scale put \(m=b^J\), \(X=m^2b^{100}\), \(Q=(\log q)/6\). Choose a dilation \(u\in H\) and use \(E=\mathrm{core}\) or \(E=L\). Write
\[
 U=\log E-\log u,\quad y_p=\log(p/X),\qquad
 \nu=\sum_{y_p\in U}w(p)\delta_{y_p}-\mathbf1_U(y)\,dy/6.
\]
The weight is \(\log p/(2(p-1))\) for \(p>23\) represented by \(2h^2+hd+3d^2\), zero otherwise. A prime on a shared endpoint occurs once. The positive sum is exactly \(M=E.\mathrm{weight}(u/X,w)\) by the band membership definition. The subtracted measure has mass \(D=|U|/6\le Q\), with equality for \(L\), because log intervals have disjoint interiors. Both measures lie in \([-2\log b,2\log b]\). One can use the core throughout.

## Removing the constant Fourier term

Choose \(0<\omega\le\pi/(6\log b)\) once per scale. For \(x=\omega y\), \(|x|\le\pi/3\) on the support. For integers \(N\ge1\), write \(B_N={2N\choose N}\), \(\epsilon=1/B_N\). Define
\[
 P_N(x)=1-\frac{(2-2\cos x)^N}{B_N}
 =2\sum_{k=1}^N(-1)^{k+1}\frac{{2N\choose N-k}}{B_N}\cos(kx).
\]
Expand \((1-e^{ix})^N(1-e^{-ix})^N\) to obtain the coefficients. The constant term cancels on the full circle. On our support \(1-\epsilon\le P_N\le1\). Let \(C_k=\int\cos(k\omega y)\,d\nu(y)\), subtracting the continuous baseline on each log interval by the sine antiderivative. Then
\[
 S=\int P_N(\omega y)d\nu
  =2\sum_{k=1}^N(-1)^{k+1}\frac{{2N\choose N-k}}{B_N}C_k,\qquad
 (1-\epsilon) M-D\le S\le M-(1-\epsilon)D.
\]
Thus \(M-Q\le(S+\epsilon Q)/(1-\epsilon)\). Take \(N=\lceil\log_2 m\rceil\). Since \(B_N=\prod_{j=1}^N(1+N/j)\ge 2^N\), we have \(\epsilon\le1/m\). For any fixed \(0<\eta<1\), the bound \(S\le(1-\eta)b/m\) gives \(M<Q+b/m\) as soon as \(\eta b>Q+b/m\). This last condition holds eventually. The same proof works if the bound on S holds after averaging over a probability law of permitted dilations, by linearity and existence of a point below the strict threshold. With a single q and this estimate for every parameter choice at all sufficiently large scales, the conclusion is StrictSigned. No all-trials ArithmeticBound follows.

With \(\omega=\pi/(6\log b)\) the highest frequency is at most \(\pi J/(6\log 2)+\pi/(6\log b)\). This is bounded for fixed J even as the number of harmonics grows. The coefficient absolute sum is \(4^N/B_N-1\), so separate absolute estimates incur a loss of order \(\sqrt N\). A signed estimate of this particular combination is preferable.

## What the clocks supply

For the product \(\exp(I\alpha)\exp(J\beta)\) in this order, real part plus the K coordinate equals \(\cos(\alpha-\beta)\). For prime clocks use \(\alpha=-2k a y_p,\ \beta=-2k a' y_p\) with \(2|a-a'|=\omega\). A known common phase shift centers raw log p at log X. Normalize, power and multiply at each prime before summing. The same holds with a sufficiently small powered frequency gap. No choice based on the slot or branch is required for this even test. The prime phases are computable directly. No identification with the measured Super Zeta quartet radii is assumed.

This test loses handedness. At 73 the two Gaussian signs are opposite at exactly the same log p. With opposite equal weights both cancel at every prime-only frequency. A signed separation argument on distinct phase nodes must merge such terms or keep separate marked channels. A maximum lower bound for one harmonic cannot supply this upper bound. Because the polynomial is nearly constant on the support, the signed upper estimate remains a substantive arithmetic requirement.
