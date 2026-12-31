# The coupled estimate actually needed for a dilation dip

Written consequence of [Scale](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean), [Band](../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean), the local table in [EllipseInverse30](../../ellipse-inverse30/README.md) and the definitions of [PhaseSigned29](../../phase-signed29/PhaseSigned29.lean).

The sufficient test [Long (5)](../../ellipse30/Long.md) can be weakened in three ways. The box can be narrowed on its expensive side. The normalized error can be almost \(b/m\), instead of \(O(1/m)\). Finally, one can average the signed discrepancy in the dilation direction **before** maximizing over lifts of a fundamental interval. No rate for the arithmetic discrepancy is asserted here.

## Normalization and the exact one-sided direction

Fix one integral \(q>1\), then any admissible \(J,c\) in ScaleParams. Write \(l=\log b,\ Q=\log q,\ m=b^J=q^u,\ X=m^2 b^{100}\). The constants \(J\ge100000\), \(c>0\) are fixed as b grows. Take a fixed probability density \(\rho\) smooth and compactly supported in \((0,c)\), and \(W(x)=\rho(-\log x)/x\). For \(Z=Xe^y\) put
\[
 D(y)=\frac{T_0(Z)-T_1(Z)}Z
     =\frac1Z\sum_n(\Lambda_0(n)-\Lambda_1(n))W(n/Z)-1.
\]
The local table gives \((\Lambda_0-\Lambda_1)(p^j)=3\log p\) on turn primes when \(3\nmid j\), and zero in every other case, including 23. Thus the entire uncentered reading is nonnegative. In particular dropping higher powers gives a one-sided upper comparison for the prime-only expression without charging their absolute size.

Use the explicit local identification that for \(p>23\), the primes represented by \(Q_1\) are exactly the turns. In the form-count Euler table this follows from \(m(p)-a(p)=3B(p)/2\). The target is the larger [PhaseSigned29.wt](../../phase-signed29/PhaseSigned29.lean), namely \(\log p/(2(p-1))\) on these primes. Uniformly in \(|y|\le2l\),
\[
 6\sum_p \mathrm{wt}(p)\rho(\log(Z/p))
     \le 1+D(y)+O_\rho(\log Z/Z).
\]
Indeed \(Z^{-1}W(p/Z)=\rho(\log(Z/p))/p\) and \(1/(p-1)-1/p=1/(p(p-1))\). The support forces \(p>Ze^{-c}\), eliminating the exceptional small primes for large b. Even counting all integers proves the displayed error, which is \(o(b/m)\). This also covers the smaller weight \((p-1)\log p/(2p^2)\) with no such correction.

Let \(V=\log L.\mathrm{carrier},\ H_*=\log H.\mathrm{carrier}\). If \(a+[0,c]\subset H_*\), extend the core to the full L band by nonnegativity of the weight. Fubini and \(v=a+t+\log(p/X)\) yield
\[
 6\int\rho(t)\ \mathrm{core.weight}(e^{a+t}/X,\mathrm{wt})\,dt
   \le Q+\int_V D(v-a)\,dv + o(b/m).                        \tag{1}
\]
Here \(|V|=Q\). The estimate is uniform in the band, since all pointwise errors are integrated over fixed length Q. Therefore one needs a signed upper error below \(6b/m\) with enough margin for the displayed error. The replacement of D by any smoothed coupled residual divided by Z with uniform error \(o(b/m)\) is harmless. This includes (1) of [Principal](Principal.md) in its stated ranges.

## Exact use of the width of H

Write \(d_*=c^2J\). In log coordinates H consists of at least \(cJ l\) intervals, pairwise disjoint up to endpoints, each of length at least c. Thus \(|H_*|\ge d_* l\). If \(d_*>2\) no regular scales exist. Otherwise the smallest left endpoint a is at most \((1-d_*)l\). For that endpoint and \(v\in V\subset[-l,l]\),
\[
 -(2-d_*)l\le v-a\le 2l,\qquad
 m^2b^{98+d_*}\le Z\le m^2b^{102}.
\]
Consequently either of the following one-sided tests suffices uniformly on this restricted range for every sufficiently large admissible b, with R denoting \(T_0-T_1\) or a valid residual:
\[
 R(Z)\le C Z^\beta,\quad
       \beta<1-\frac{J-1}{2J+98+d_*},
 \qquad\text{or}\qquad
 R(Z)\le C\sqrt Z\,b^{50+d_*/2-\epsilon}\quad(\epsilon>0).
\]
Both give \(R(Z)/Z\le o(b/m)\) by using only the lower endpoint, and then (1) gives a dilation with strict inequality. These are different sufficient conditions. Compared with \(\sqrt Z b^{49}\) this allows a strictly larger power. In any transfer costing \(Z^{\sigma+o(1)}\), the same threshold for \(\beta\) applies directly to \(\sigma\) if the only objective is the dip. This relaxation is for StrictSigned. It does not establish the stronger old pointwise inequality.

## A test retaining the actual fundamental band

Since L covers under powers of q, the projection of V onto one period \([0,Q)\) is surjective. Its integer multiplicity is at least one everywhere and has integral Q. Hence almost every fiber has exactly one point of V. For any probability measure \(\lambda\) on valid dilation starts, put
\[
 G(v)=\int D(v-a)\,d\lambda(a),\qquad
 \mathcal M(\lambda)=\int_0^Q
   \max_{\substack{n\in\mathbb Z\\-l\le t+nQ\le l}}
            G(t+nQ)\,dt.
\]
For large b the maximum is over a nonempty finite set. The same recipe works with the permitted normalized residual. Averaging (1) over \(\lambda\) gives an upper error at most \(\mathcal M(\lambda)+o(b/m)\). No positive part is needed inside the integral. A measurable maximizing choice exists by taking the least maximizing index on each fiber. This proves sharpness for arbitrary measurable selectors of one lift per residue. The actual regular bands may satisfy further constraints. For **every** eligible H at sufficiently large admissible b, it suffices that **some** \(\lambda\) depending on H satisfy
\[
 \mathcal M(\lambda)\le(6-\epsilon)b/m
\]
for fixed \(\epsilon>0\). This allows cancellation both among the starts and across the residues within one period. For the true prime sum the density averaged over these starts remains nonnegative and supported inside H.

The following sufficient condition removes H as well as L. Choose \(0<\theta<1\), use a bump supported inside \((0,\theta c)\), and fix \(0\le\alpha<(1-\theta)d_*\). The set E of starts for intervals of length \(\theta c\) inside their H components, further restricted by \(a\le(1-\alpha)l\), has length at least \(((1-\theta)d_*-\alpha)l\). Indeed shortening each component by \(\theta c\) retains at least the fraction \(1-\theta\), and the discarded upper strip has length \(\alpha l\). Use normalized Lebesgue measure on E. For every \(v\in[-l,l]\),
\[
 G(v)\le
 \frac{\int_{-(2-\alpha)l}^{2l}D(y)_+\,dy}
 {((1-\theta)d_*-\alpha)l}.
\]
It therefore suffices that the numerator be
\[
 \le (6-\epsilon)\frac{(1-\theta)d_*-\alpha}{Q}
           (\log b)\,\frac b m.                              \tag{2}
\]
The smoothing width, factor \(\log b\), power b, and moving lower endpoint are explicit. The short uniform window, all integer scales, and \(C/m\) bound in PhaseSigned29.WindowBound are different requirements. No implication back to that stronger statement has been used.

## Kernel freedom and sign constraints

Any extra polynomial in \(w=s-1\) supported in degrees \(r+1\) and above can be added to either Taylor correction in [Principal](Principal.md). At fixed degree with bounded coefficients the same argument works. Degrees \(O(r)\) and coefficients bounded by \(\exp(O(r\log(2r)))\) still fit the stated error. The convolution unit shows the original full sum is unchanged, and the higher zero at 1 needed in each comparison survives. The resulting change in the normalized **total** residual is \(o(b/m)\) in the allowed range. Consequently \(\mathcal M\) changes by at most Q times that uniform error, even after taking the infimum over probability measures. This freedom can simplify the evaluation of individual blocks, but cannot reduce a genuinely excessive total by its leading order.

There is also an obstruction to pointwise sign pricing. For \(r\ge1\) both kernels have integral zero by their Mellin transforms at 1. For each fixed turn count t, \(K_{0,r}-(-1/2)^tK_{1,r}\) has integral zero as well. A continuous function of one sign and integral zero must vanish. Thus a proposal to fix the sign on **all** real arguments for two different values of t would force both kernels to vanish identically. This is impossible. For instance an identically vanishing signed kernel would imply \(-F'_1/F_1\) is a polynomial in \(s-1\) on the real ray \(s>1\), by \(\widehat W(s)>0\). The series tends to zero as \(s\to+\infty\) and has nonzero first coefficient at 2. A sign bound limited to the actual weighted population would be a different, substantive input.
