# What individual high points can pay for

Nick, a single point of excess gives a local certificate. Keep the prime places selected there. The low readings already give enough information to use those places over a small interval. We can therefore count isolated peaks as well as peaks that persist.

## The prime statement

Fix a finite Galois field \(K/\mathbb Q\) of degree \(d\) and a project digit prime \(Q\) with \(q=Q.q\ge10^6\). Write \(a_g(p)\) for the total normalized weight of places over the rational prime \(p\) with the project's Frobenius predicate \(g\).

**Lean theorem.** There exist \(A,W>0\) and an integer \(N\) such that, for all sufficiently large real \(Y\),
\[
\left|\left\{t\in[\log Y,2\log Y]\ \middle|\
 \exists g,\ \sum_{e^t\le p\le qe^t}a_g(p)\frac{\log p}{p}
 \ \ge\ \frac{\log q}{d} + A\frac{(\log Y)^N}{\sqrt Y}
 \right\}\right|\le W.
\]
Here \(|\cdot|\) is Lebesgue measure in the specified logarithmic coordinate. Both endpoints of the prime interval are included. All directions use the same exceptional set. [Interval theorem](ArcPrime.lean) · [Exact types](ArcIndex.log)

This is a one-sided estimate. The exceptional proportion is at most \(W/\log Y\). The denominator is fixed at \(\sqrt Y\) across the test range, including its far end \(y=Y^2\). The constants and exponent are existential and need not be small. The proof uses the historical tensor machinery. The earlier no-excess and downstream ERH theorems are absent from the proof of the interval estimate.

**More general Lean theorem.** Let \(h=\log q\). For some positive integer \(D\), all sufficiently large \(T\), and every closed fundamental band \(L\subset [T^{-D}, T^D]\) with at most \(e^{30T}\) pieces, the same bound \(W\) holds on \([T,2T]\) with
\[
 \sum_{p:\ e^{-t}p\in L} a_g(p)\frac{\log p}{p}
 \ \ge\ \frac h d + A T^{51D+1}e^{-T/2}.
\]
The constants are uniform over the class. The exceptional set can change with \(T,L\). A fundamental band has log length \(h\) and its \(q\)-dilates cover the positive axis. Different intervals may touch at endpoints. A band can be chosen after specifying the scale. The estimate gives no bound for the union of exceptional sets over all such bands. [Band theorem](ArcBands.lean)

## 1. Which interval does the signal control?

Use the notation of the [receiver construction](Report.md), with \(m=b^J\), \(X=m^2 b^{100}\). For a prime tagged at \(x_0\), the low-reading proof gives
\[
 f(y)\ge\tfrac34 y\quad\text{whenever}\quad |\log y-\log x_0|\le r.
\]
The certificate survives adding later sensors. For admissibility exponent \(C\) and low installation allowance \(m^{-j}\) per lane, take
\[
 H_* = 3(C+j)+1,\qquad \eta=m^{-H_*},\qquad r=\eta^2,\qquad \rho=r/1000.
\]
The equality \(\eta(m^{C+j})^3=1/m\) pays for the resolution. The scale checks are \(m\ge100\), \(m\ge16h+100\), \(b\ge12(h+8)\) and \(H_*\log m\le b\). [Low tag](ArcTube.lean) · [Resolution](ArcTune.lean) · [Installation](ArcInstall.lean)

At \(x_0=e^z\le b/X\), freeze the actual prime set and its tags. Every selected prime exceeds \(m\). Its membership in \(x_0^{-1}L^\circ\) supplies the certificate on the entire small window, even if its membership would change at a different center. The sensor's upper profile plus the required slack fits under \(3y/4\) everywhere on this window. Thus the **same** gain estimate holds across the window. [The key use of the frozen set](ArcCenter.lean)

The outer control comes from the tag. We have made no continuity assumption about the prime sum. A single high point finances one small window. A whole readout requires enough of them.

## 2. How much high mass is sufficient?

Suppose the actual extra width is at most \(E\ge0\), in addition to the usual admissibility, and choose \(\tau\ge0\). Put
\[
 k=d(E+8d+22+2\tau),\quad
 F_0=E+1+\tau+\log(8000(k+1))+2H_*\log m.
\]
For the core and the original weight \(w_g(p)=a_g(p)(p-1)\log p/p^2\), consider the set
\[
 S_g(F)=\left\{z:e^z\le b/X,\quad
 \sum_{e^z p\in L^\circ} w_g(p)\ge h/d+ F/m\right\}.
\]
If \(|S_{g^{-1}}(F_0)|\ge4k\), there are at least \(\lceil k/\rho\rceil\) points separated by \(2\rho\). Indeed, if every finite separated subset has fewer than \(k/\rho\) members, take one of largest size. Its intervals of radius \(2\rho\) cover the entire set and have total length strictly below \(4k\). This proof also works on the infinite tail. [Covering](ArcCover.lean)

The inverse radius in the packing count cancels against the inner length provided by each sensor. For the price we still pay a logarithm of the count,
\[
 1+\tau+\log(8(k/\rho+1))
 \le 1+\tau+\log(8000(k+1))+2H_*\log m.
\]
This is the source of the logarithm in the point estimate. [Logarithmic cost](ArcMass.lean) · [Supply](ArcSupply.lean) · [Point receiver](ArcReceiver.lean)

The receiver serves the same deterministic questions, with the same normalized price bound as in the main argument,
\[
 m^{-j}+b^{-39}+\tfrac32e^{-\tau}+(5+\tfrac1{50})e^{-t},\qquad t\ge1.
\]
In particular \(j=0,\tau=0,t=1\) costs strictly less than 10. Put the fixed signed display with lower price 10 into this exact input. Its \(C,E\) are fixed. This yields \(|S_g(A\log m)|<4k\) at sufficiently late scales, and the union over all \(g\) costs at most \(4kd\). [Price collision](ArcTest.lean) · [All directions](ArcVolume.lean)

## 3. Put back the whole band and the ordinary weights

Use the domain \(b/U\le e^z\le b/X\), so every counted prime is at most \(U\). In logarithmic coordinates the discarded part of \(L\) has length at most \(m^{-3}\). Each prime sees a translate of that same set. Integrating the lost weight in \(z\) and applying the threshold \(1/m\) bounds the exceptional length by
\[
 m\,m^{-3}\sum_{p\le U}\frac{\log p}p\le \frac{2\log U}{m^2}.
\]
The estimate on primes comes directly from \(n=\lfloor U\rfloor\). For \(p\le n\), the exponent of \(p\) in \(n!\) is at least \(\lfloor n/p\rfloor\ge n/(2p)\). Sum against \(\log p\) and use \(\log(n!)\le n\log n\). Touching endpoints have measure zero and are handled in the band length identity. [Logarithmic volume](ArcBand.lean) · [Integrated loss](ArcLoss.lean) · [Factorial estimate](ArcFactor.lean) · [Finite range](ArcRange.lean)

Take \(U=\exp(m^2)\). The cost in length is at most **two** per direction, even over that range. The ordinary weight exceeds the original weight by \(a_g(p)\log p/p^2\). At \(x=e^z\) we have \(1/p\le bx\) and \(p\le b/x\). The total correction is bounded pointwise by
\[
 2bx\log(b/x)\le 1/m.
\]
[Ordinary weights](ArcOrdinary.lean) · [Comparison](ArcFull.lean)

Consequently the following is sufficient for the receiver. On \(b\exp(-m^2)\le e^z\le b/X\), the ordinary full-band sum in direction \(g^{-1}\) reaches
\[
 h/d+(F_0+2)/m
\]
on a set of logarithmic length **strictly greater** than \(4k+2\). The first unit of extra numerator pays for the change of weights. The next pays for restoring the edges outside that set of length two. This implication still uses the receiver's readiness, compatibility, admissibility and width hypotheses. [Exact construction](ArcTrigger.lean)

## 4. How to choose the scale for every real \(Y\)

To turn the scale result into an estimate in \(Y\), we must allow \(J\) and the regularity constant \(c\) to change. The proof tracks finitely many conditions \((\log m)^i\le b\) until a single exponent \(D\) and a single cutoff \(B\) suffice. The constants precede **all** regular scale parameters. For \(B\le b\) and \((\log m)^D\le b\), the full-band exceptional length at surplus \(A_0\log m/m\) is bounded by a constant \(W\), simultaneously over all directions. [Filter](ArcHorizon.lean) · [Fixed display](ArcWord.lean) · [Uniform theorem](ArcUniform.lean)

With \(T=\log Y\), take
\[
 b=q^{\lceil\log(T^D)/\log q\rceil},\qquad
 J=\left\lfloor\frac{T-99\log b}{2\log b}\right\rfloor,\qquad m=b^J .
\]
Eventually \(J\ge100000\), \(T^D\le b\le qT^D\) and
\[
 2\log m+99\log b\le T < 2\log m+101\log b\le3\log m .
\]
We may use \(H=[1,b]\), \(c=1/\log m\). The ordinary test range contains \(e^{-t}\) for every \(T\le t\le2T\). Moreover
\[
 e^{30T}\le m^{95},\qquad
 \frac{\log m}{m}\le q^{51}T^{51D+1}e^{-T/2}.
\]
The endpoint inclusions and these comparisons are exact inequalities in the [grid](ArcGrid.lean), [scale setup](ArcSetup.lean) and [location](ArcLocation.lean) lemmas.

For any of the allowed fundamental bands, discard components too thin to provide a buffer, then trim the rest. The loss in logarithmic length is at most \(8b\,\#L/m^{100}\le m^{-3}\) for large \(m\). This supplies a regular core for every such band without an extra minimum width assumption. [Trimming](ArcRegular.lean)

Apply the uniform theorem and reflect \(z=-t\). This proves the band estimate. The choice \(L=[1,q]\) proves the displayed prime interval result. [General bands](ArcBands.lean) · [Prime intervals](ArcPrime.lean)

The [pointwise argument](Sharp.md) investigates how to remove the exceptional set. Its proof status is recorded separately.
