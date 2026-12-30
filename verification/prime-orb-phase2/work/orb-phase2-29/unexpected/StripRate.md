# Sharp uniform convergence of the marked pair on the whole strip

**Written deduction from the [disk estimate](MarkedStrip.md).** Use its \(d,s,\rho,p,c,R,D,T_L,z_n\) and denote the limiting cap pair at \(L\) by \((P_*(L),Q_*(L))\). Let \(E_n(L)\) be the maximum of the two absolute coordinate errors at physical step \(n\). Then
\[
\boxed{\displaystyle
\lim_{n\to\infty} n\sup_{|\Im L|\le\rho}E_n(L)
=\frac{4e^s}{|1+\bar p|}.}
\tag{1}
\]
Moreover a sequence \(L_n\) in the strip attains this asymptotic constant if and only if
\[
n^2\mathop{\mathrm{dist}}\nolimits(L_n,\{i\rho,-i\rho\})\longrightarrow0 .
\]
The transition has an explicit complex profile.

## The perturbed scalar return

Slot exchange and complex conjugation reduce matters to \(x=\Re L\ge0,\ 0\le y=\Im L\le\rho\), since both preserve the error. At the upper tip put
\[
a=(1+\bar p)/2,\qquad b=p-c,\qquad
\lambda^2=i(1+s)(L-i\rho)/\rho,\quad 0\le\arg\lambda\le\pi/4.
\]
We use the square root in this sector, including zero by continuity. In the local coordinate \(u=a(p-z)\) the scalar return is
\[
u'=u+\lambda^2-u^2+O(|u|^3+|\lambda|^2|u|+|\lambda|^4).
\tag{2}
\]
Indeed \(T_{zz}(p)=1+\bar p\) and \(\partial_L T(p)=(1+p)/(i\rho)\) at the tip. The expansion is analytic in \(u,\lambda^2\). The fixed root \(u_*=\lambda+O(\lambda^2)\) follows by substituting \(u=\lambda v\), dividing the fixed equation by \(\lambda^2\), and applying the implicit function theorem at \(v=1\). Since \(ab\) has positive real and imaginary parts,
\[
\Re(\lambda/(ab))\ge c_1|\lambda|
\]
for a fixed \(c_1>0\) throughout the sector. Thus this root is inside \(D\) for small nonzero \(\lambda\), because the normalized disk coordinate is \(1-u/(ab)\). It must be the selected fixed point by uniqueness in \(D\). Its scalar multiplier is \(\mu=1-2\lambda+O(\lambda^2)\), so \(1-|\mu|\ge c_2|\lambda|\).

## Entering a neighborhood on the right time scale

In the right half-plane coordinate
\[
W=\frac{2ab}{u}-1
\]
let \(G_\lambda\) be the conjugated return. At \(\lambda=0\), the endpoint proof in [MarkedStrip](MarkedStrip.md#convergence) shows
\[
\Re(G_0(W)-W)\ge\eta>0,\qquad |G_0(W)-W|\le C
\]
on \(\Re W\ge0\). Boundedness follows by continuity on the finite closed half-plane and the finite limit at infinity. For the perturbed map one has
\[
|G_\lambda(W)-G_0(W)|\le C'|\lambda|^2(1+|W|)^2
\quad\text{if }|\lambda|(1+|W|)\le\delta
\tag{3}
\]
for a sufficiently small fixed \(\delta\). In fact the two disk maps differ by \(O(|\lambda|^2)\) uniformly on the closed disk by analytic parameter dependence. The unperturbed distance from their normalized output to 1 equals \(2/|G_0(W)+1|\ge c_3/(1+|W|)\). The perturbed denominator is at least half as large there. Subtract the Cayley transforms to obtain (3).

Choose \(\delta\) so the right side in (3) is at most \(\eta/2\). Both initial points \(z_0=0,z_1=L\) remain in a compact subset of \(D\) near the tip. For each parity \(z_{2j+e}\), \(e=0,1\), its half-plane iterates \(W_j\) have bounded initial modulus and uniformly positive initial real part. Therefore for some small fixed \(\gamma>0\), and \(j\le J=\lfloor\gamma/|\lambda|\rfloor\),
\[
c_4(j+1)\le\Re W_j\le |W_j|\le C_4(j+1).
\tag{4}
\]
Indeed the modulus increases by at most \(C+\eta/2\) each step where (3) applies. Choose \(\gamma\) small and then \(|\lambda|\) small to keep the upper bound inside (3), and sum the real drift. For \(\lambda=0\) take \(J=\infty\).

For \(0<|\lambda|\) small, both \(|\lambda|W_J\) and \(|\lambda|W_*\) lie in a fixed compact subset of the open right half-plane by (4) and \(W_*=2ab/u_*-1\). Their pseudohyperbolic distance
\[
r_J=\left|\frac{W_J-W_*}{W_J+\overline{W_*}}\right|
\]
is at most some \(r_0<1\). Moving \(W_*\) to zero in the disk, the return has the form \(\zeta h(\zeta)\) with \(|h|\le1,\ |h(0)|=|\mu|\). Schwarz–Pick gives
\[
r_{j+1}\le r_j\,\frac{r_j+|\mu|}{1+r_j|\mu|}
\le r_j(1-c_5|\lambda|)\qquad(j\ge J).
\]
Consequently \( |\lambda|W_j\) stays in a compact subset of the half-plane for all \(j\ge J\). Indeed pseudohyperbolic disks of fixed radius below one with centers in a compact subset have compact union there. The displayed distance formula then gives \(|W_j-W_*|\le C_5 r_j/|\lambda|\). Undoing \(W\) yields
\[
 |u_j-u_*|\le C_6 |\lambda|\exp(-c_5 j|\lambda|)\qquad(j\ge J),
\tag{5}
\]
where \(u_j=a(p-z_{2j+e})\). The fixed factor from \(J|\lambda|\le\gamma\) is absorbed in \(C_6\). In particular if \(m|\lambda|\to\infty\) along a sequence approaching the tip then \(m|u_m-u_*|\to0\).

## Scaling limit

Suppose \(m\to\infty\) with \(\tau=m\lambda\) in a bounded subset of the closed sector. Uniformly for \(0\le j\le m\) the estimates just proved give
\[
 |v_j|\asymp j+1,\qquad v_j=1/u_j=(W_j+1)/(2ab).
\]
For \(j>J\) use \(|W_j|\asymp1/|\lambda|\) and \(\gamma\le j|\lambda|\le|\tau|\). The constants may depend on the bound on \(|\tau|\). For \(j\) larger than a fixed constant, (2) now implies
\[
v_{j+1}=v_j+1-\lambda^2v_j^2+O(1/(j+1)).
\]
Indeed \(|u_j|\asymp1/(j+1)\) and \(|\lambda|=O(1/(j+1))\), so the relative perturbation in reciprocating is \(O(1/(j+1))\) and the second-order remainder contributes \(O(1/(j+1))\) in absolute value. Enlarge the constant for the bounded initial segment, using (4).

For \(V_j=v_j/m\) this is Euler approximation with mesh \(1/m\) to
\[
V'=1-\tau^2 V^2,\qquad V(0)=0,\qquad V(t)=\tanh(\tau t)/\tau
\]
with \(V(t)=t\) at zero parameter. There are no poles on \(0\le t\le1\) in this sector. The solution and two derivatives are uniformly bounded on bounded parameter sets. The discrete states are bounded too. Hence the errors in \(V\) satisfy
\[
e_{j+1}\le(1+C/m)e_j+C/(m(j+1))+C/m^2,\qquad e_0=O(1/m).
\]
Summation gives \(e_m=O(\log(m+1)/m)\). The exact value \(V(1)\) is bounded away from zero on compact parameter sets. Reciprocating once more and using \(u_*=\lambda+O(\lambda^2)\) gives
\[
m(u_m-u_*)=\tau(\coth\tau-1)+O\left(\frac{\log(m+1)}m\right)
=\frac{2\tau}{e^{2\tau}-1}+O\left(\frac{\log(m+1)}m\right).
\tag{6}
\]
The removable value at \(\tau=0\) is one. This is uniform over both starting parities.

For the physical pair use \(P_n=e^{z_n},\,Q_n=z_{n+1}/L\). With \(\tau=n\lambda/2\) bounded, the difference of at most one scalar return index in (6) changes its parameter by \(O(1/n)\). The profiles are analytic on the compact sector including zero. Both output scale factors approach \(e^s\), since \(|e^p|=1/\rho=e^s\). Thus
\[
 n E_n(L)=\frac{4 e^s}{|1+\bar p|}
 \left|\frac{2\tau}{e^{2\tau}-1}\right|+O\left(\frac{\log(n+1)}n\right).
\tag{7}
\]
This gives the transition on the scale \(|L-i\rho|\asymp n^{-2}\). Equation (5) gives \(nE_n(L)\to0\) when \(n|\lambda|\to\infty\) near the tip.

## Maximization and the unbounded strip

For \(z=X+iY,\ X\ge|Y|,\ X>0\), we have \(|e^z-1|>|z|\). If \(X\ge1\), use \(e^X-1\ge(e-1)X>\sqrt2 X\). For \(0<X\le1\),
\[
|e^z-1|^2=(e^X-1)^2+2e^X(1-\cos Y)
\ge X^2+X^3+Y^2-Y^4/12 > X^2+Y^2.
\]
Hence (7) reaches its limiting maximum only when \(\tau\to0\).

Outside any fixed neighborhood of the tip in the reduced quadrant the compact image bound in [the disk proof](MarkedStrip.md#convergence) is uniform, including \(x\to\infty\) by the tail estimate there. The two seeds after at most two scalar returns range in a fixed compact subdisk. The hyperbolic contraction therefore makes both \(z\) errors uniformly exponentially small. For the second physical coordinate use division by \(L\) away from zero, and \(Q_n=e^{-L e^{z_{n-1}}}\) on a bounded neighborhood of zero for \(n\ge1\). This proves the same estimate on physical errors for all sufficiently large \(n\).

Taking subsequences, every sequence of strip parameters either stays uniformly away from the tips or approaches one of them after further extraction. In the latter case take a further subsequence on which the scaled parameter converges in the closed sector or tends to infinity in modulus. The bounds above prove (1) and characterize every asymptotically maximizing sequence, since the exact tips attain the limiting constant. The sign and slot symmetries transfer these conclusions to the whole strip.
