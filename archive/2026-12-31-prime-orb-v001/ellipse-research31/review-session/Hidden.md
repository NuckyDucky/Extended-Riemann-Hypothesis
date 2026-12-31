# Recovering the turn reading when the area vanishes

For every natural number \(n>1\), the cube has zero zeroth moment, zero first moment and zero signed area at tilt one. Its second logarithmic moment nevertheless gives the exact weight of the **base** prime if \(n\) is a turn prime power, irrespective of its exponent. The two ways to read the same information are especially clear at a sixth power.

## Why it survives

Use the full divisor pairs \(dr=n\). Let \(a_0=m,\ a_1=a\) be the mass and signed coefficients, let \(\mu_b*a_b=\mathbf1_{\{1\}}\), and write \(D f(n)=f(n)\log n\). The paired moment \(M_k(\theta,n)\) means
\[
 (\mu_0*D^k a_0)(n)-\theta(\mu_1*D^k a_1)(n).
\]
Both factors of every pair must be retained before estimation. Define \(\Lambda_b=\mu_b*Da_b\), \(\Delta=\Lambda_0-\Lambda_1\). For \(n>1\) the signed determinant is \(M_0M_2-M_1^2=-M_1^2\). This loses the last vertex. Differentiate \(a_b*\Lambda_b=Da_b\) once, multiply by \(\mu_b\), and subtract the two rows. The result is
\[
 M_2(1,n)=\log n\,\Delta(n)+(\Delta*(\Lambda_0+\Lambda_1))(n)\ge0.
\]
The local table makes both convolution factors nonnegative. This is checked in [SecondProduct31](../tools/area-product/SecondProduct31.lean).

On a cube the first term vanishes. A nonzero convolution term would need two prime powers. If the bases differ, their valuations in \(n^3\) are multiples of three, so the first factor vanishes. If the bases agree, \(n\) is a prime power. The [prime-power computation](../tools/area-memory/AreaCube31.lean) yields
\[
 P(n)=\frac{M_2(1,n^3)}{2\log n}=
 \begin{cases}
 3\log p & n=p^j,\ j>0,\ p\text{ a turn},\\
 0 & \text{otherwise}.
 \end{cases}
\]
Set \(P(1)=0\). The ramified prime contributes zero. In particular, at \(31^3\) the area vanishes, whereas \(M_2(1,31^3)=6\log^2 31\). The [joined consumer](../tools/area-all/CubeRead31.lean) checks the prime-power, off-support and area statements together.

## What goes back into the original sum

One has \(P(n^3)=P(n)\), \(\Delta(n^3)=0\), and \(P(n)=\Delta(n)\) away from cubes. For any real weight \(W\) vanishing at and above some natural \(N\),
\[
 \boxed{\displaystyle \sum_{n<N}\Delta(n)W(n)=
 \sum_{n<N}P(n)\big(W(n)-W(n^3)\big).}
\]
This is [readCube_window](../tools/area-all/CubeRead31.lean#L61). It keeps the old weight and every sign. The reindexing uses the injectivity of cubing on natural numbers. If the centered reading subtracts \(Z\), subtract that same \(Z\) after this substitution. A mask depending on the inverse factor alone need not descend to a function of the product.

The [adversarial calculation](unexpected/Review.md) also shows why the exponent three is minimal. When \(3\nmid e\), \(n=31\cdot59\) contributes \(12\log31\log59\) to \(M_2(1,n^e)\), even though \(n\) is not a prime power. The written argument covers every positive \(e\). Its 14,848 profiles and eight counterexamples are additional finite tests.

## A cross-check on the original triangle

At \(p\ne23\), let \(\ell=\log p\) and \(E_\theta(p)=-\det_\theta(p)\). The two columns below agree exactly after the indicated normalizations.

| Class at \(p\) | \(\frac{2}{3}\sqrt{E_{-1/2}(p)}/\ell\) | \((M_2(-1,p^6)/\ell^2-40)/12\) |
|---|---:|---:|
| Swap | 0 | 0 |
| Turn | 1 | 1 |
| Identity | 2 | 2 |

The unnormalized second moments are \(40,52,64\) in units of \(\ell^2\). The first moment at that sixth power is always \(4\ell\). At \(23^j\) the first moment stays \((1-\theta)\log23\), while the second is \((1-\theta)(2j-1)\log^2 23\). The area stays constant and the vertex moves. The [power proof](../tools/area-memory/README.md), [holistic review](holistic/Review.md) and [class comparison](../openai/Specialization.md) give the normalizations and the separate ramification rule.

## Evidence

The [successful joined check](../tools/area-all/Check2.log) prints eight standard axiom reports. See [the checked statements](../index/modules/CubeRead31.md) and [the graph workflow snapshot](../matrix/cube-window-latest.json) for their separate status. The [boundary analysis](holistic/Boundary.md) and [independent check](BoundaryReview.md) concern the size of the centered reading. The cube identity is a coefficient identity at every finite cutoff.
