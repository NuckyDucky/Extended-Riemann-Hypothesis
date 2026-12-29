# All nonplanar fixed circles at an imaginary lift

**Written classification.** Fix \(Y>0,\ L=iY\). A nonplanar fixed pair of the ordered quaternion map gives two positive winding radii. The equal-radius construction extends to a two-index family. There is at most one circle for each ordered pair of intervals, and every sufficiently high pair of matching parity works, even with arbitrarily unequal indices. The number with both radii at most \(X\) is
\[
\frac{X^2}{2\pi^2}+O_Y(X).
\]
One ordinary record specifies the circle. A single common \(j\) mark recovers its phase as well. The [Lean proof](../../../../orb-cylinder/proofs/SignedOrbit.lean#L91) of the latter injectivity also covers every nonreal complex lift independently of this classification.

## Equations and converse

Write \(A=YP=(a,p,z)\), \(B=YQ=(d,q,w)\), using the [complex transverse convention](SpireShift.md#a-strict-contraction-over-two-inverse-steps). Put \(r=|\Im(iB)|,\ s=|\Im(-iA)|\), where \(\Im\) denotes the full imaginary quaternion vector. At a fixed point \(A=Y\exp(iB), B=Y\exp(-iA)\), set
\[
\lambda=Y e^{-q}\sin r/r,\qquad \mu=Y e^p\sin s/s.
\]
Both transverse coordinates are nonzero as soon as one is, so both radii and sines are nonzero. The quaternion formula gives
\[
a=Y e^{-q}\cos r,\ p=\lambda d,\ z=\lambda i w,\qquad
d=Y e^p\cos s,\ q=-\mu a,\ w=-\mu i z .
\]
Consequently \(\lambda\mu=1\), and both sines have the same sign \(\sigma\). Also
\[
|A|^2=a^2+\lambda^2r^2=\lambda^2(q^2+r^2)=\lambda^2|B|^2.
\]
For \(x>0\) off the multiples of \(\pi\), put
\[
F(x)=x/|\sin x|,\quad f(x)=x\cot x,\quad J(x)=\log F(x)+f(x).
\]
Then \(|B|=F(r)\), \(|A|=F(s)\), \(p=f(s)\), \(q=-f(r)\). The exact scalar system is
\[
 J(r)=J(s)=t,\qquad Y=F(r)F(s)e^{-t},\qquad
 \delta^2=1-\cos^2r-\cos^2s>0. \tag{2}
\]
The positivity condition is equivalent to \(|\cot r\cot s|<1\) by multiplying out. Conversely for every solution of (2) with matching signs and every unit complex number \(\omega\), set
\[
\begin{aligned}
A&=F(s)(\cos r,\sigma\cos s,\delta\omega),\\
B&=F(r)(\cos s,-\sigma\cos r,-\sigma i\delta\omega).
\end{aligned}
\]
The coordinates give back \(r^2=|B|^2-q^2\) and \(s^2=|A|^2-p^2\). Equation (2) gives \(Y e^{-q}=F(s)\) and \(Y e^p=F(r)\), hence \(\lambda=\sigma F(s)/F(r)\), \(\mu=\lambda^{-1}\). Substitution proves both exponential identities. Different \(\omega\) give different fixed pairs. On the diagonal \(B=-\sigma iA\), so negative-sine circles reverse the usual frame.

## Monotone scalar test

On each interval \(I_n=(n\pi,(n+1)\pi)\),
\[
J'(x)=\frac{1-F(x)^2}{x}<0.
\]
The range is all real numbers for \(n\ge1\), by the opposite one-sided pole limits of \(f\), and \((-\infty,1)\) for \(n=0\). Write \(r_n(t)=J^{-1}_{I_n}(t)\). For matching parity \(n,m\) set \(r=r_n(t),s=r_m(t)\) on the common range and solve \(Y(t)=Y\) with \(Y(t)=F(r)F(s)e^{-t}\). There is at most one solution since
\[
(\log Y(t))'=\frac{f(r)-1}{F(r)^2-1}+\frac{f(s)-1}{F(s)^2-1}-1<0.
\]
Each summand before the minus one is at most \(1/(F+1)<1/2\). At \(t\to-\infty\), \(Y(t)\to\infty\). For two positive indices the upper endpoint is \(+\infty\), with \(Y(t)\to0\) since \(F(x)^2=x^2+f(x)^2\) and \(0<f(x)=t-\log F(x)\le t\) near the left ends. With a principal index the upper endpoint is \(1\), with positive excluded limit \(F(r_n(1^-))F(r_m(1^-))/e\), defining \(F(0)=1\) by continuity. After solving, retain precisely the solutions with \(\delta^2>0\). Thus the principal diagonal keeps just \(\pi/4<r<3\pi/4\). The ordinary fixed readings \(\ell_A=\log(|A|/Y),\ell_B=\log(|B|/Y)\) give \(r^2=Y^2e^{2\ell_B}-\ell_A^2,\ s^2=Y^2e^{2\ell_A}-\ell_B^2\) directly.

## Counting and a concrete off-diagonal example

Suppose \(n,m\ge1\). Let \(R=\max(r,s)\), \(T=\max(F(r),F(s))\), \(C=|\log Y|\). The scalar equations imply \(\max(|f(r)|,|f(s)|)\le\log T+C\). Since \(T\le R+\log T+C\le R+T/2+C\),
\[
|\cot r\cot s|\le\frac{(\log(2(R+C))+C)^2}{\pi R}.
\]
The bound tends to zero uniformly as the larger index grows. A principal index paired with \(m\ge1\) requires \(Y>m\pi/e\), so only finitely many such circles occur. Of the positive-index ordered pairs up to \(X/\pi\), half up to bounded rounding have matching parity. Removing a bounded exceptional set and allowing \(O(X)\) pairs meeting the cutoff intervals gives the count above.

At \(Y=1\), take \(n=2,m=4\). This solution exists and has \(|\cot r\cot s|<(\log(10\pi))^2/(8\pi^2)<1\) using \(rs>8\pi^2\). The two radii are genuinely different. [HigherCircles.far_circle](../../../../liu-cylinder/research/HigherCircles.lean#L79) uses one radius, and [cross_orbit](../../../../liu-cylinder/research/HigherCircles.lean#L5) mixes different fixed pairs to get a period-two orbit. Here both slots together are fixed at every step.

## The same obstruction with a signed mark

Fix \(Y>0\), the physical \(j\) axis, and a bound \(|t|\le T\) independent of \(N\) on the mark amplitude. Use the two even interval pairs \((n,m)=(N,N),(N+2,N)\) for large even \(N\), always with \(\omega=1\). Thus \(Q_j=0\), \(P_j=|A|\delta/Y\). These fixed circles belong to the compact construction in [SpireShift](SpireShift.md#a-full-shift-with-the-phase-preserved) by the uniqueness per itinerary. In that construction the first inverse of a fixed \(A\) has index \(n\) and the second has index \(m\). The corresponding forward symbol is in the opposite order.

Write \(U=|A|,\ V=|B|\), \(\alpha=\log(U/Y),\ \beta=\log(V/Y)\). Both norms are comparable to \(N\) with constants independent of \(N\), and
\[
V^2=r^2+\alpha^2,\quad U^2=s^2+\beta^2,\quad
s\cot s=\beta,\qquad \delta^2=1-\alpha^2/V^2-\beta^2/U^2.
\]
Compare both fixed pairs using \(\Delta\) for differences. Initially \(\Delta r,\Delta s=O(1)\) by the intervals and \(\alpha,\beta=O_Y(\log N)\). It follows that \(\Delta U,\Delta V=O_Y(1)\), thus \(\Delta\alpha,\Delta\beta=O_Y(1/N)\). Because \(s\) stays in a common interval, the derivative of \(s\cot s\) has magnitude at least \(s-1/2\), giving \(\Delta s=O_Y(N^{-2})\). Subtract the equations for \(U^2\) and divide by the sum of the two \(U\)'s. This gives \(\Delta U=O_Y((\log N)/N^2)\). In the last equation \(\delta\to1\) and the marked difference consequently satisfies
\[
\Delta\delta=O_Y(\log^2 N/N^3),\qquad
\Delta P_j=O_Y(\log^2 N/N^2),\qquad \Delta Q_j=0.
\]
Thus even **both** ordinary and common-axis marked log records stay within \(O_{Y,T}(1/N)\) of one another, for all times and all allowed amplitudes. Coordinatewise adversarial errors half that distance can produce identical transcripts, including for adaptive bounded amplitude choices. A separate \(k\) axis, an amplified probe, or another noise model changes the experiment. This is sharp for uniform decoding in the stated model by the unmarked upper guarantee.

## Numerical cross-check

[Rings.py](Rings.py) compares the scalar inverse calculation with iteration of the two inverse branches and then substitutes into the original Cartesian equations. For \(Y=1\), intervals \(2,4\), it gives \(r\approx7.515062391,\ s\approx13.989885666,\ \delta\approx0.931627415\). The log includes a negative-sine example and an unequal high pair at \(Y=0.51\), all with maximum computed residual below \(5\cdot10^{-13}\). At \(N=128\) the above two nearby labels differ by about \(0.01544\) in ordinary logs and \(0.00132\) in the signed coordinates. Another 1,500 seeded random two-leg trials checked the box, inverse formula, chord decrease and all four endpoint noise choices per leg. These are floating-point consistency checks. The proofs use exact formulas and inequalities.
