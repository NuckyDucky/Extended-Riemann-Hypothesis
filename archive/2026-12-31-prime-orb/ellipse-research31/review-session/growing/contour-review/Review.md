# The two contours and the anchored Mellin sequence

Independent review · 31 December 2026

**The proposed signs and normalizations work.** The continuation formula with the added periodized term holds on \(e^{-\pi}<|q|<1\), as a meromorphic identity. The unit circle itself is a natural boundary. A fixed-depth contour gives a shorter proof and a way to compute two roots directly without any spectral inputs. The numerical experiment below uses the analytic kernel. Exact knowledge of the infinite sequence also determines the answer, but a finite noisy prefix alone does not implement this contour evaluation.

[Checker](Contour.py) · [128 bits](Contour128.log) · [192 bits](Contour192.log)

## A logarithmic derivative without branch choices

Put \(t=e^y\), \(f(y)=1+t^2/\cosh^2t\), and use the meromorphic expression
\[
g(y)=\frac{f'(y)}{f(y)}=\frac{2t^2(\cosh t-t\sinh t)}
 {\cosh t(\cosh^2t+t^2)},\qquad h(y)=e^{-y/2}g(y).
\]
The complex integrands require no branch of \(\log f\). In \(-\pi/2<\Im y\le0\) the right half-plane condition \(\Re t>0\) excludes the poles of \(f\). Its zeros correspond exactly to \(u=it\) with positive real and imaginary parts and \(\cos^2 u-u^2=0\). There are no zeros for real y. The roots are simple, since a repeated zero of \(\cos u-\sigma u\), \(\sigma=\pm1\), would give \(\sin u=-\sigma\), hence \(\cos u=0\) and \(u=0\), a contradiction. The two sign factors have no common zero. Thus the poles of \(g\) are precisely
\[
y_j=\operatorname{Log}u_j-i\pi/2,\qquad
\operatorname{Res}_{y_j}g=1,\quad
\operatorname{Res}_{y_j}h=e^{i\pi/4}a_j,\qquad a_j=u_j^{-1/2}.
\]
Here the square root uses the principal branch. The positive-quadrant classification is recorded in [QuartetLevels](../../../../grand-rh-publish/lean/SuperZeta/QuartetLevels.lean#L126).

Set \(Q(y)=e^{-\pi+2iy}\), \(q_j=Q(y_j)=e^{2i\operatorname{Log}u_j}\), \(v(\rho)=(\pi+\log\rho)/2\). The line \(L_\rho=\mathbb R-i v(\rho)\) maps to the circle of radius \(\rho\). For \(r=e^{\Re y}\), uniformly on a fixed closed substrip \(0\ge\Im y\ge-v>-\pi/2\), the left tail of \(h\) is \(O(r^{3/2})\), and its right tail is \(O_v(r^{5/2}e^{-2r\cos v})\). Indeed \(|\cosh t|\ge\sinh(\Re t)\) on the right, and Taylor expansion applies on the left. These estimates exclude far-away poles, justify the horizontal integrals and kill vertical sides at infinity.

For every integer \(\ell\), provided \(e^{-\pi}<\rho<1\) misses all pole moduli, the lower horizontal edge runs left to right on the counterclockwise rectangle. Therefore
\[
D_\ell(\rho)=\frac{e^{-i\pi/4}}{2\pi i}
 \left(\int_{L_\rho}-\int_{\mathbb R}\right)h(y)Q(y)^\ell\,dy
 =\sum_{|q_j|<\rho} a_j q_j^\ell .
\]
If two radii enclose exactly one new pole, their moment difference \(d_\ell\) satisfies \(u=d_0^{-2}\) and \(q=d_1/d_0\). Neither a winding correction nor a determinant is needed in this one-pole case.

## A fixed line proves the continuation

Use [the correction and square-root change of variables](../../../../grand-rh-publish/lean/SuperZeta/Reference.lean#L172) and [entireCorrection_eq](../../../../grand-rh-publish/lean/SuperZeta/MellinContinuation.lean#L215). At \(s=1/4+ik\) integration by parts on the real line gives
\[
F(k)=\frac{2s\sin\pi s}{\pi}\int_{\mathbb R}e^{-2sy}\log f(y)\,dy
=\frac{1}{2\pi i}\int_{\mathbb R}h(y)
 \left(e^{i\pi/4}e^{-\pi k-2iky}-e^{-i\pi/4}Q(y)^{-k}\right)\,dy .
\]
Both boundary terms vanish. The sign in the second term comes from the sine. Write \(G(q)=\sum_{k\ge0}F(k)q^k\) initially on \(|q|<e^{-\pi}\), where both geometric series converge absolutely. Define
\[
A(q)=\frac{e^{i\pi/4}}{2\pi i}\int_\mathbb R
 \frac{h(y)}{1-e^{-\pi}q e^{-2iy}}\,dy,\quad
B_L(q)=\frac{e^{-i\pi/4}}{2\pi i}\int_L\frac{h(y)}{1-q/Q(y)}\,dy .
\]
Then \(I_{\mathbb R}=A-B_{\mathbb R}=G\) on the initial disk. Fix any admissible \(R<1\). On that initial disk the second denominator has no zero between the real line and \(L_R\). Shifting just this term proves
\[
\boxed{G(q)=A(q)-B_{L_R}(q)+\sum_{|q_j|<R}\frac{a_j}{1-q/q_j},\qquad |q|<R.}
\]
The extension follows because the two displayed integrals are holomorphic there by uniform domination on compact subsets. Patches with different depths agree by uniqueness. The residue of \(G\) at \(q_j\) is **\(-a_jq_j\)**. Different indices have distinct moduli by the strict angular order. The true Taylor radius is \(|q_0|\), which exceeds \(e^{-\pi}\).

This proof immediately gives an independent coefficient bound. For all \(k\ge0\),
\[
\left|F(k)-\sum_{|q_j|<R}a_jq_j^{-k}\right|
\le\frac{\|h\|_{L^1(\mathbb R)}e^{-\pi k}
      +\|h\|_{L^1(L_R)}R^{-k}}{2\pi}.
\]
One can obtain it directly by applying the \(D_{-k}\) formula before summing the geometric series. The dependence on the chosen depth matters near a pole.

For \(e^{-\pi}<|q|<R\) the additional moving poles in the shift of \(B\) are
\[
y_q+m\pi=-\frac{i}{2}\operatorname{Log}q-\frac{i\pi}{2}+m\pi,\quad m\in\mathbb Z.
\]
The derivative of \(1-q/Q(y)\) is \(2i\) at these poles. Taking the vertical endpoints between successive moving poles and then passing to infinity gives
\[
G(q)=I_{\mathbb R}(q)-\frac{e^{-i\pi/4}}{2i}
 \sum_{m\in\mathbb Z}h(y_q+m\pi).
\]
The same tail bounds give local normal convergence away from poles, and a logarithm branch change just reindexes the sum. At a collision with a static pole the assertion is meromorphic. At \(|q|=e^{-\pi}\) the fixed-line expression avoids any principal-value prescription. The unmodified real-axis integral on the outer annulus would omit the entire periodized correction.

The boundary \(|q|=1\) cannot be crossed meromorphically anywhere. The [radius strip](../../../../grand-rh-publish/lean/SuperZeta/MellinCylinderRotation.lean#L46) gives \(|u_j|=\pi(j+1)+O(1)\) and the [horizontal strip](../../../../grand-rh-publish/lean/SuperZeta/QuarterLine/QuartetShiftBounds.lean) gives \(\Re u_j=\pi(j+1)+O(1)\). Hence \(\arg u_j\to0\). For any \(\phi\), let \(j+1\) be the nearest integer to \(e^{\pi m+\phi/2}/\pi\) as \(m\to\infty\). Then \(2\log|u_j|=2\pi m+\phi+o(1)\), so genuine poles \(q_j\to e^{i\phi}\). A meromorphic function on a neighborhood of this point cannot admit that accumulation.

## What grows

For a positive circle orientation let
\[
C_\ell(\rho)=\frac1{2\pi i}\oint_{|q|=\rho}G(q)q^{\ell-1}\,dq.
\]
By the residues at zero and the spectral poles,
\[
D_\ell(\rho)=
\begin{cases}
-C_\ell(\rho)&\ell>0,\\
F(-\ell)-C_\ell(\rho)&\ell\le0 .
\end{cases}
\]
In particular \(D_\ell(.5)-D_\ell(.4)=C_\ell(.4)-C_\ell(.5)\). For \(\ell=0\) omitting \(F(0)\) would be an error in the individual moments. It cancels in the difference.

The origin is fixed. Increasing the radius retains every earlier pole in the cumulative count, and increasing depth reaches arbitrarily many poles as \(\rho\uparrow1\). There is no moving integer observation window. Differencing adjacent cumulative values isolates a band in the complex plane. This is a nested contour construction determined by the exact Taylor germ. There are two different input models. Direct evaluation uses knowledge of the meromorphic kernel. Given only a finite list \(F(0),\ldots,F(N)\), a contour integral of its Taylor polynomial would give no spectral poles at all. Indeed adding \(q^{N+1}/(1-q/b)\) preserves that prefix while changing the pole content in the unrestricted meromorphic class. This observation is not a lower bound for a narrower prescribed model. Sample-only finite-prefix reconstruction would require an additional continuation or approximation argument.

## A finite, root-free interval check

For these radii it suffices to take \(-1\le\Re y\le3\). If \(|t|\le e^{-1}\), then \(|\cosh t|\ge|\cos(\Im t)|\ge\cos(e^{-1})>|t|\). For \(|t|\ge e^3>20\) and depths at most \(v(.5)\), \(\Re t\ge |t|\sin((\log2)/2)>|t|/3\). Then \(|\cosh t|\ge\sinh(|t|/3)>|t|\), for instance by the cubic term in the hyperbolic sine. No zeros lie outside the finite rectangle at these depths. Integrating **all four sides** thus gives exactly the infinite-line moment difference by residues, without numerical tail truncation.

[Contour.py](Contour.py) uses python-flint 0.9.0 complex balls and no stored roots. It covers the edges by 235 and 166 interval boxes respectively, checking that \(g\) is finite throughout. It integrates \(g/(2\pi i)\) on each boundary. Since \(f\) has no poles inside, this is an integer zero count. The two ball enclosures each isolate 1. The program also computes \(d_0,d_1,d_2\), compares \(d_0^{-2}\) to the separate direct coordinate integral \(\oint i e^y g(y)\,dy/(2\pi i)\), and checks \(q=d_1/d_0\), the rank-one moment identity and the root equation. The count and residue argument justify the recovered coordinates. Merely containing zero in an approximate equation residual would not do so.

| Annulus | Count | Modulus of q | Recovered upper coordinate, rounded |
|---|---:|---:|---|
| \(e^{-\pi}<\lvert q\rvert<0.4\) | 1 | 0.284230494877768 | \(2.486885698908560+1.809361341295703i\) |
| \(0.4<\lvert q\rvert<0.5\) | 1 | 0.441216321350654 | \(5.869560377347614+2.544885766885709i\) |

The direct integral at 192 bits encloses each real and imaginary coordinate within \(5\cdot10^{-54}\) for the first root and \(4\cdot10^{-53}\) for the second around its printed **full-precision** center. Both precisions passed. The logs retain the full intervals. These are external numerical checks of the contour side and written proofs of the analytic identities. I did not run a separate numerical integration of the continued generating function or a Lean build.

To reproduce from ERH-Local, run

~~~powershell
$p = 'work/orb-integrated30/review/maintest/Scripts/python.exe'
$d = 'work/ellipse-research31/review-session/growing/contour-review'
& $p -B "$d/Contour.py" 128
& $p -B "$d/Contour.py" 192
~~~

Signed · Codex, independent contour reviewer

