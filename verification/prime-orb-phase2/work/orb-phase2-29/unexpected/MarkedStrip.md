# The marked cap converges on the entire central strip

**Computer-assisted theorem.** Let \(d=\cos d\) in \((0,1)\), \(s=\sin d,\ \rho=e^{-s}\). For every complex lift \(L\) with \(|\Im L|\le\rho\), the actual ordered orbit
\[
(P_0,Q_0)=(1,1),\qquad (P_{n+1},Q_{n+1})=(e^{LQ_n},e^{-LP_n})
\]
converges to a fixed pair. Except at \(L=\pm i\rho\) the selected pair attracts, with locally geometric convergence of the cap. At each tip convergence is of order \(1/n\). This resolves the marked convergence question posed in the sharp strip note. The proof uses [integer interval arithmetic](StripCheck.py) for two compact boundary checks. Run log. The remainder is written analysis.

## A single disk for the whole right half-strip

Swapping the slots sends \(L\) to \(-L\), so assume \(\Re L\ge0\). Write
\[
z_0=0,\quad z_1=L,\quad z_{n+2}=T_L(z_n),
\qquad T_L(z)=L\exp(-L e^z).
\]
Then \(P_n=e^{z_n}\) and \(LQ_n=z_{n+1}\) by induction. At \(L=0\) the pair is constant. Set
\[
p=s+i d,\qquad c=1/4,\quad R=|p-c|,\qquad D=\{z:|z-c|<R\}.
\]
We have \(|p|=1,\ 0.85<R<0.86,\ \rho<0.51\). The central estimate is
\[
T_L(\overline D)\subset D
\quad \text{except possibly at }(L,z)=(i\rho,p),(-i\rho,\bar p),
\tag{1}
\]
where the indicated boundary points are fixed. This estimate is for the scalar two-step return, with its actual signs.

First, if \(x=\Re L\ge32\), then for \(z\in\overline D\) we have \(\Re e^z\ge e^{-0.61}\cos(0.86)>1/4\) and \(|\Im e^z|\le e^{1.11}<4\). Hence
\[
|T_L(z)|\le(x+1)e^{-x/4+3}\le33e^{-5}<0.6<R-c .
\]
The elementary estimates follow for instance from \(e^{0.61}<2,\ \cos(0.86)\ge1-0.86^2/2>1/2,\ e^{1.11}<4\), by the exponential series. On the remaining rectangle \(0\le x\le32,\ |y|=|\Im L|\le\rho\), apply the maximum modulus principle to \(T_L(z)-c\), first on the \(z\) disk then on the \(L\) rectangle. The right edge is already handled. Conjugation preserves the disk and conjugates the parameters, so the compact tests needed are exactly
\[
L=x+i\rho\quad(0\le x\le32),\qquad L=iy\quad(0\le y\le\rho),
\qquad z(t)=c+(p-c)e^{it},\quad -4\le t\le4 .
\]
The parameter interval covers the entire circle. The strictness away from the two equality cases follows from the same principle. In the \(L\) variable the function is nonconstant since its derivative at zero is one, and in \(z\) it is nonconstant for \(L\ne0\).

## Compact bound and the neutral corner

Put \(H=|T_L(z(t))-c|^2-R^2\). The [certificate](StripCheck.py) covers the corner \(0\le x\le1/16\) on the top edge or \(0\le \rho-y\le1/16\) on the left edge, in each case \(|t|\le1/16\), by proving
\[
 H_x<0\text{ on the top piece},\qquad H_y>0\text{ on the left piece},\qquad
 H_{tt}<0\text{ at }L=i\rho,\ |t|\le1/16 .
\]
Indeed \(i\rho e^p=-\bar p\), \(T_{i\rho}(p)=p\) and \(T'_{i\rho}(p)=1\), so at the corner point \(t=0\) both \(H\) and \(H_t\) vanish. Integrating the signs proves strict negativity everywhere else in these pieces.

For verification put \(U=L e^z,\ E=e^{-U},\ T=LE,\ g=T-c\). Then
\[
 T_L^{\rm par}=E(1-U),\quad T_z=-TU,\quad T_{zz}=T_z(1-U),\quad
 T_t=T_z\,i(z-c),\quad T_{tt}=T_{zz}(i(z-c))^2-T_z(z-c).
\]
With the Euclidean scalar product, \(H_x=2g\cdot T_L^{\rm par},\ H_y=2g\cdot(iT_L^{\rm par}),\
H_{tt}=2(|T_t|^2+g\cdot T_{tt})\). The remainder of the two edges is covered adaptively by strict upper bounds on \(H\) itself. The log gives 16,592 accepted direct rectangles on the top edge and 650 on the left. The signs are tested before conversion to display decimals.

Every interval endpoint is an integer divided by \(2^{96}\). Products and divisions round outward. The Dottie root is bracketed by opposite signs of \(\cos t-t\) at the two reported grid endpoints, using monotonicity. For point evaluations, reduce by repeated halving to \(|t|\le1/2\), take Taylor series of \(\exp t\) or \(\exp(it)\) through degree 26, and add a radius \(2^{-96}\) to each component. Indeed \(2/(2^{27}27!)<2^{-96}\). Repeated squaring undoes the reduction. Monotonicity encloses the real exponential on intervals, and each trigonometric component uses a midpoint enclosure enlarged by the maximum displacement, since both are 1-Lipschitz. All assertions are enabled by a startup check. No numerical package is required.

## Both marked seeds enter

Always \(0\in D\). If \(0\le x\le0.6\), then \(|L-c|^2\le0.35^2+0.51^2<R^2\). For \(x\ge0.6\), use
\[
|T_L(L)|\le \sqrt{x^2+0.51^2}\,\exp\{-e^x(0.86x-0.51^2)\}.
\]
Indeed \(\Re(L e^L)=e^x(x\cos y-y\sin y)\), with \(\cos y\ge1-0.51^2/2>0.86\). The upper bound decreases since its logarithmic derivative is at most \(1/x-e^x(0.86(1+x)-0.51^2)<0\) there. At \(0.6\) the bound is below \(0.8/(1+1.8(0.516-0.51^2))<0.6\). Thus \(z_1\) or \(z_3\) belongs to \(D\), even for very large real parts. This step is needed because a trap for one parity does not control the other automatically.

## Convergence

Away from the tips the scalar return has compact image in \(D\) by (1). Normalize \(D\) to the unit disk and call the return \(h\). Choose \(q<1\) with \(|h|<q\). Schwarz–Pick on \(h/q\) gives
\[
|h'(z)|\frac{1-|z|^2}{1-|h(z)|^2}\le
 q\frac{1-|h(z)|^2/q^2}{1-|h(z)|^2}\le q.
\]
Thus it is a strict contraction of the complete hyperbolic disk. Both subsequences converge geometrically to the same interior fixed point \(z_*\), and the observed pair converges to \((e^{z_*},z_*/L)\). Its two-step scalar multiplier has modulus below one. The geometric estimate holds locally uniformly by compactness and continuity, also near the imaginary axis away from the tips using the slot symmetry. At \(L=0\) one can read the second component as \(e^{-L e^{z_*}}\).

Here is a direct argument for the upper tip, independent of the existing center segment proof. Put \(a=p-c\), \(h(\zeta)=(T_{i\rho}(c+a\zeta)-c)/a\). Then \(h(1)=h'(1)=1\) and
\[
\kappa=h''(1)=(1+\bar p)a,\qquad \Re\kappa=(1+s)(1-c)>0.
\]
Conjugate by \(C(\zeta)=(1+\zeta)/(1-\zeta)\) onto the right half-plane. The return \(G=C\circ h\circ C^{-1}\) satisfies \(G(w)=w+\kappa+O(1/w)\) as \(w\to\infty\). On the finite imaginary axis \(\Re(G(w)-w)>0\) by strict inclusion away from the touching point. This continuous boundary function has a positive lower bound because its limit at infinity is positive. The minimum principle on growing right half-disks gives \(\Re(G(w)-w)\ge\eta>0\) throughout the half-plane. Iterates therefore satisfy \(G^m(w)=m\kappa+O_w(\log(m+1))\). Undoing the transformation on each parity gives
\[
\lim_{n\to\infty}n(p-z_n)=\frac4{1+\bar p},\qquad
\lim_{n\to\infty}n\max\{|P_*-P_n|,|Q_*-Q_n|\}=\frac{4 e^s}{|1+\bar p|},
\]
where \(P_*=e^p,\ Q_*=p/(i\rho)\). The lower tip follows by conjugation.

## Relation to earlier checks

The strip note supplies a separate fixed-locus calculation and sampled evidence for cap convergence. The marked centerline treats \(\Re L=0\). The [ordered quaternion restriction](../../../../liu-cylinder/DottieWords.lean#L19) identifies the exact complex initial-value convention. The present proof supplies a global forward invariant disk and tracks both marked parities. It concerns the planar cap, without any claim that a nonplanar initial state enters this disk. It is a computer-assisted proof with no new Lean replay.
