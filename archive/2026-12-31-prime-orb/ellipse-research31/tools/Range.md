# How little split weight still detects a common pole?

Written argument for the two rows of [Long](../../ellipse30/Long.md). I use the prime-power table from [Quaternion](Quaternion.md), the real-axis nonvanishing input and Landau argument in [Dottie](Dottie.md), and the common strip estimates of [Population](../obstruction/Population.md). The argument is about detection by a hypothetical one-sided upper estimate. It does not supply that estimate.

## Result

Take **one** nonnegative smooth probability bump W compactly supported in \((e^{-c},1)\), and \(1/2\le\alpha<1\). Write \(L_i(s)=-F'_i(s)/F_i(s)\) for the logarithmic derivatives and
\[
 T(n)=\Lambda_0(n)-\Lambda_1(n),\qquad I(n)=\Lambda_0(n)+2\Lambda_1(n).
\]
At unramified prime powers these mark the turn and identity powers with values \(3\log p\) and \(6\log p\), respectively. Each row has unit mean. I also counts \(3\log 23\) at the ramified powers. Put \(w(s)=\int W(x)x^{s-1}dx\), so \(w(1)=1\).

Choose any nonzero finite positive measure \(\nu\) supported on \([0,b]\), \(0<b<1/2\), with **no atom at zero but positive mass in every neighborhood of zero**. Let
\[
 q(x)=\int x^{-v}\,d\nu(v),\qquad
 M(Z)=1+\int w(1-v)Z^{-v}\,d\nu(v).
\]
Then \(q(x)\downarrow0,\ M(Z)\to1\). A single scalar
\[
 \boxed{\displaystyle
 H(Z)=\frac{1}{M(Z)}\sum_n\big[T(n)+q(n)I(n)\big] W(n/Z)-Z
 }\tag{1}
\]
has the following property. If for every \(\epsilon>0\),
\[
 H(Z)\le C_\epsilon Z^{\alpha+\epsilon}\quad\text{eventually},\tag{2}
\]
then **neither \(F_0\) nor \(F_1\) has a zero in \(\Re s>\alpha\)**. This includes equal positive multiplicities, and even zeros of w itself need no exception. A single estimate with right side \(C Z^\alpha\) also suffices. The converse with the \(\epsilon\) slack follows by contour shifting as explained below. At \(\alpha=1/2\) the functional equations give the critical-line conclusion for the two functions and hence for the sextic product \(F_0F_1^2\). This is a criterion for the fixed example, not a replacement for a proof over general fields.

The distinction between \(q(n)\) and \(q(Z)\) is consequential. Using one common convex mixture at each Z still detects every common pole visible to w, but can miss a zero of w. In (1) the same fixed W is used at every prime power. The weights and the deterministic centering change. On its support \(q(Z)\le q(n)\le e^{bc}q(Z)\), and \(1\le M(Z)\le1+e^{bc}q(Z)\). Thus the relative perturbation of the turn coefficient and the absolute weight on the identity channel are \(O(q(Z))\).

### Relation to the squared local reading

At \(n=p^j\) the power table gives, with \(D_\theta=2+\theta^2\),
\[
 \frac{(\Lambda_0-\theta\Lambda_1)^2}{D_\theta\log p}
 =T(n)+r_\theta\big(I(n)-T(n)\big)
 -\tfrac32 r_\theta [p=23]\log 23,
 \qquad r_\theta=\frac{2(1-\theta)^2}{3D_\theta}.
\]
Indeed the pairs of traces in units of \(\log p\) are \((2,2),(2,-1),(0,0),(1,1)\), including even inert powers and all multiples of three among turn powers in the first pair. The formula follows by four substitutions. At the Dottie fixed point \(\delta=\cos\delta\) the weight is approximately 0.017824. For (1) take \(r_\theta=q(n)/(1+q(n))\) and multiply the reading by \(1+q(n)\). If \(\nu\) has mass at most \(1/2\), this determines a unique \(\theta\in[0,1]\) since \(r_\theta\) decreases continuously from \(1/3\) to zero. Then \(1-\theta\sim3\sqrt{q(n)/2}\). Restoring the ramified correction costs \(O_{W,\nu}(1)\) per Z because a fixed multiplicative interval contains only boundedly many powers of 23. Dividing by \(M(Z)\) makes the deterministic main term exactly Z. Omitting the denominator but still subtracting Z would leave a drift of order \(Zq(Z)\).

## Proof by positive shifts

Set \(J=L_0+2L_1\), \(B=L_0-L_1\) and \(t=\log Z\). For \(\Re s>1\) the Laplace transform of \(M(e^t)H(e^t)\) for \(t\ge0\) equals
\[
 w(s) B(s)-\frac1{s-1}
 +\int\left(w(s)J(s+v)-\frac{w(1-v)}{s+v-1}\right)d\nu(v).
 \tag{3}
\]
Absolute convergence follows from the Euler products and the finite measure. Compact support below one allows the full Mellin substitution even at the lower limit \(Z=1\). The centering in (3) removes the apparent pole at \(s=1-v\) for every v by the divided difference of w. Since neither row has a real zero above \(\alpha\), the right side is holomorphic near every real point above \(\alpha\), uniformly in the bounded shift. This nonvanishing is the particular arithmetic input, supplied on \(1/2<\sigma<1\) by the discriminant-23 folds in Dottie and at 1 by regularity of \(F_1\) and the simple mass pole.

The Landau step needs just one sign. For fixed \(\epsilon\) subtract \(MH\) from a sufficiently large multiple of \(e^{(\alpha+\epsilon)t}\) on the eventual tail. The result is nonnegative and has a transform regular along the real axis above \(\alpha+\epsilon\). Its abscissa of convergence cannot lie there. Otherwise Taylor expansion at a real point just to the right of that abscissa, inside a disk of continuation across it, extends the defining integral to the left by monotone convergence of the exponential series. Adding the finite initial interval back proves holomorphy of the transform of \(MH\) in \(\Re s>\alpha+\epsilon\). Letting \(\epsilon\) decrease proves it throughout the desired half-plane.

Suppose a zero remains. At its imaginary height choose the rightmost zero \(\rho\) of either function with \(\Re\rho>\alpha\). This exists by discreteness and the Euler region. Its height is nonzero. If the multiplicities are \(m_0,m_1\) with absent zeros assigned multiplicity zero, then \(J\) has residue \(-m_0-2m_1\ne0\). Approach \(\rho\) horizontally from the right. Formula (3) continues along this ray since all shifts are real and nonnegative. The rightmost choice and compactness give a neighborhood of \(\rho\) on which subtraction of the pole of J at \(\rho\) makes the integrated remainder holomorphic. In detail, the compact segment \(\rho+[0,b]\) meets no other pole, and all nearby translates of the regularized function are uniformly bounded on a smaller tube. Consequently for small real \(x>0\) the transform is
\[
 A(x)+w(\rho+x)\left(\frac{m_1-m_0}{x}-(m_0+2m_1)S(x)\right),\qquad
 S(x)=\int\frac{d\nu(v)}{x+v},
 \tag{4}
\]
where A is holomorphic at zero. If the transform were holomorphic there, division by the non-identically-zero w would imply a **meromorphic** continuation of S at zero, even when w vanishes to high order.

Such a continuation is impossible. Since \(x S(x)\to\nu(\{0\})=0\), any meromorphic continuation would be regular there. Monotone convergence of the derivatives along positive x would imply
\[
 \frac{(-1)^k S^{(k)}(0)}{k!}=\int v^{-k-1}\,d\nu(v).
\]
An infinite moment is already a contradiction. If every moment is finite, then for any \(a>0\) these Taylor coefficients in absolute value exceed or equal \(\nu((0,a))a^{-k-1}\). Their power series has radius zero. This proves (1)–(2), even for weights whose Stieltjes transform has all finite right derivatives. No estimate uniform in the order k or the mass near zero is required.

Conversely suppose the two functions have no zero in \(\Re s>\alpha\). On \(\Re s\ge\alpha+\epsilon\) and at large height their logarithmic derivatives are \(O_\epsilon(\log(3+|\Im s|))\) up to any fixed right edge. For instance the Euler lower bounds at \(2+it\), polynomial growth on the slightly larger disk from the theta continuation, Jensen's formula and the disk logarithmic-derivative estimate in Population give \(O(\log(3+|t|))\) nearby zeros each at distance at least a fixed multiple of \(\epsilon\). Use disks reaching \(\sigma>\alpha+\epsilon/2\) from the center, within the polynomial growth region \(\sigma>1/2\). The estimate is uniform for \(s+v,\ 0\le v\le b\). Shift each smoothed series separately, crossing only the pole at 1 or \(1-v\). One may shift the variable \(s+v\) to the fixed line \(\Re(s+v)=\alpha+\epsilon\) for the second series to avoid a moving pole on the contour. The residues are precisely \(Z M(Z)\). Rapid vertical decay of w on bounded strips gives the two-sided \(O_\epsilon(Z^{\alpha+\epsilon})\) bound. Take \(\epsilon<1-\alpha\), as larger exponents follow immediately.


## Three nearby tests and their different blind spots

1. **One common weight at each Z.** Let \(T_W(Z)=\sum T(n)W(n/Z)-Z\) and similarly \(I_W\). The convex mixture
\[
 (1-q(Z))T_W(Z)+q(Z)I_W(Z)=T_W(Z)+3q(Z)\sum_n\Lambda_1(n)W(n/Z)
 \tag{5}
\]
has transform \(w(s)B(s)-1/(s-1)+3\int w(s+v)L_1(s+v)d\nu(v)\). Its horizontal singular part at a zero \(\rho\) with \(w(\rho)\ne0\) is \(w(\rho)((m_1-m_0)/x-3m_1 S(x))\). A nonzero residue of the first term cannot be canceled since \(xS(x)\to0\). Equal positive multiplicities force the Stieltjes obstruction. If needed choose the rightmost **visible** zero at this height, since those killed by w are regular in both unshifted products. Thus (2) excludes every visible zero, including common zeros. A single W nonvanishing at all relevant zeros suffices. One can choose it by dilating an arbitrary starting log density by a factor \(a\in(0,1)\). At any fixed \(\rho\), the new value is \(w(1+a(\rho-1))\), analytic in a and one at zero. Avoid the countable union of exceptional sets. This existence argument does not identify an effective good dilation.
2. **Pointwise convex mixture at n.** With \(T(n)+q(n)(I(n)-T(n))\) and unaltered main term Z, the transform has \(3w(s)\int L_1(s+v)d\nu(v)\) as its added term. This detects even w-invisible \(F_1\) zeros by the meromorphic obstruction, and detects unshared visible \(F_0\) zeros by the ordinary pole. An isolated \(F_0\) zero killed by w contributes nothing. Formula (1) adds the mass channel too and removes this exception. More generally the added channel can have residues of one strict sign on all candidate multiplicity pairs.
3. **A fixed shift of the split sample.** In (5) one may replace \(I_W(Z)\) by \(a^{-1}I_W(aZ)\) for a fixed \(a>0\), keeping the subtraction \(q(Z)T_W(Z)\). This contributes the analytic factor \(a^{s-1}\) to the split transform, up to an entire correction from changing the lower limit. At a visible equal-multiplicity zero the Stieltjes coefficient is now \(-(m_0+2m_1)a^{\rho-1}w(\rho)\ne0\), so detection is unchanged. At unequal visible multiplicities the unshifted simple pole still dominates. A constant change of sample scale by itself does not repair a vanishing w. In contrast, changing the *exponent* in the Mellin argument via \(n^{-v}\) produces \(w(s)J(s+v)\), the reason (1) works with arbitrary W.

## Rates, limits and the meaning of cost

* **Any logarithmic power.** For \(B>0\), use \(d\nu(v)=v^{B-1}dv/\Gamma(B)\) up to b. Then \(q(e^t)=t^{-B}+O_B(e^{-bt/2})\) as \(t\to\infty\). The omitted part can also be used exactly, giving \(q(e^t)=t^{-B}\) for \(t>0\), with harmless modifications on a bounded initial interval. For detection, the omitted transform is regular near each rightmost zero, even though it need not be regular throughout the whole half-plane. In (5) this follows since \(s+v\) stays to the right of the chosen horizontal zero for \(v\ge b\), with absolute exponential decay as \(v\to\infty\) from the prime series. In (1) take n at least 2 and use the same argument with the centering integrand written as the **divided difference** in (3) near the removable point \(s+v=1\). For unbounded v the integral of \(w(1-v)\) may diverge if centered from \(Z=1\). Instead start the transform at \(Z_0>e^c\). The centered term then carries \(Z_0^{1-s-v}\), and the missing bounded initial part of the prime series has exponential decay in v. Equivalently use the finite measure \(v^{B-1}e^{-v}\,dv/\Gamma(B)\) giving \((1+\log x)^{-B}\), with the same late start if necessary. All eventual statements ignore an initial interval. The converse for unbounded shifts follows by splitting at any large fixed \(b'>1\) and using the compact argument below that point. The remainder at \(n\asymp Z\) is \(O(Z^{-b'}\mathrm{polylog}(Z))\) per weight and similarly in the centering after factoring out Z.
* **Stretched exponentials.** For \(0<a<1\), the discrete measure at \(v_j=b2^{-j}\), \(j\ge1\), with masses proportional to \(\exp(-v_j^{-a/(1-a)})\), gives \(q(e^t)=\exp(-\Theta(t^a))\). A dyadic point within a factor of two of \(t^{a-1}\) proves the lower bound. For the upper bound minimize \(vt+v^{-a/(1-a)}\), save half the exponent uniformly and sum the remaining half. No Tauberian approximation is needed.
* **Any prescribed subexponential envelope.** Let \(E(t)>0\) be bounded away from zero on compact intervals with \(\log^+(1/E(t))=o(t)\). For the same \(v_j\) put
\[
 c_j=2^{-j-2}\min(1,\inf_{t\ge0}E(t)e^{v_j t}),\qquad\nu=\sum_{j\ge1}c_j\delta_{v_j}.
\]
Each \(c_j>0\). Then \(q(e^t)\le E(t)\) while \(-\log q(e^t)=o(t)\) because each fixed atom supplies a lower bound. This covers, for example, \(E(t)=\exp(-t/\log\log(20+t))\). The measure can be concentrated arbitrarily close to zero and multiplied by any fixed positive constant. Detection remains qualitative. No uniform lower bound on a detectable finite-scale signal follows.
* **A finite schedule at each scale.** In the preceding discrete construction, replace \(2^{-j-2}\) by \(e^{-2^j}/4\) or any smaller positive summable sequence. If only \(j\le\lceil\log_2(2+\log Z)\rceil\) are used at scale Z, the omitted weights have total \(O(Z^{-2})\). Chebyshev and bounded W bound the difference of the scalar scores by \(O(Z^{-1})\), including normalization. More generally any prescribed integer budget \(N(t)\to\infty\), however slowly, works by reducing \(c_j\) further by a factor \(\exp(-2\sup\{t\ge0:N(t)<j\})\) with empty supremum taken as zero. At time t each omitted j has that factor at most \(e^{-2t}\). This is a finite sum of shifts at each Z, not a complexity bound for evaluating the prime-power series.
* **Why a genuine power loses range.** If \(q(Z)=O(Z^{-\eta})\), the common-pole mode \(Z^\rho\) in a split channel has size at most \(O(Z^{\Re\rho-\eta})\). A bound at exponent \(\alpha\) cannot see that mode for \(\Re\rho\le\alpha+\eta\). For one pure shift \(v=\eta\), the integrated pole moves exactly to \(\rho-\eta\), possibly colliding with another pole or a zero of w. For positive measures accumulating at a left endpoint \(\eta>0\) without an atom there, local Stieltjes detection moves to \(\rho-\eta\). Precisely, an upper estimate first excludes visible unshifted poles of B above \(\alpha\) if no shifted contribution has a singularity there. To avoid assuming that condition one can argue along a horizontal ray at its rightmost J zero. If \(\Re\rho>\alpha+\eta\), continue (3) along the ray to just right of \(\rho-\eta\). Any intervening unshifted B pole is either removable or already impossible since the integral is regular there. At \(\rho-\eta\) B is meromorphic and cannot cancel the nonmeromorphic Stieltjes singularity. This excludes all J zeros above \(\alpha+\eta\). With those gone, the shifted terms are regular throughout \(\Re s>\alpha\), leaving just the visible B poles there. Equal-multiplicity zeros in the remaining strip evade the test. In particular a perturbation bounded absolutely by \(O(Z^\alpha)\) by trivial summation cannot, on that information alone, turn the original criterion into a detector of all common poles.
* **Cost in the original test.** By Chebyshev, \(|H(Z)-T_W(Z)|\ll Zq(Z)\). One can make this smaller than \(Z/(\log Z)^B\) for every fixed B simultaneously, or fit any prescribed subexponential relative budget above. It still need not be \(O(Z^{1/2+\epsilon})\). A bound already proved for the turn channel therefore cannot simply be transferred by discarding the extra term. The result states exactly what the **new one-sided scalar inequality** would certify. The geometric OpenAI argument cited in the surrounding review has other hypotheses and a separate source of its upper bound. This local identity and the Landau implication do not establish those hypotheses.

## Evidence scope

The zero and strip inputs are the existing written analyses linked at the start. The earlier local engine bridge from the quaternion mixed coordinate to the path readings, documented in Quaternion, gives a geometric area identity. It does not give the derivative coefficients or (2). The local table and the argument above provide the connection being used. The prior search for Landau in Dirichlet series was also checked. No novelty or replay claim is made.


An especially simple choice uses ordinary Lebesgue measure on \([0,1/4]\). Then
\[
 q(x)=\frac{1-x^{-1/4}}{\log x},\qquad
 M(Z)=1+\int W(x)q(Zx)\,dx.
\]
The removable value at one is \(1/4\). This requires one explicit scalar weight per prime power and one known smooth normalization. [RangeCheck.py](RangeCheck.py) and [its output](RangeCheck.json) verify the four local substitutions at 101 rational parameters each, including the correction for 23. They also illustrate the Dottie value and the dyadic truncation with floating-point samples. The finite checks say nothing about the truth of (2).

