# Sharp uniform decay of the normal components

**Written refinement.** On the physical perturbation tube of [QuaternionStrip](QuaternionStrip.md), let
\[
 D_n=\max(|N(P_n)|,|N(Q_n)|),\quad
 r=\tan d,\qquad \gamma=\frac2{s(1+s)}=1.774048027\ldots .
\]
Thus \(D_n\) is the distance to the invariant complex slice in the coordinate maximum norm. Then
\[
 \sup_{\text{tube}}D_n\asymp r^n n^{-\gamma}\qquad(n\to\infty).
\tag{1}
\]
A second transition profile, different from the [physical error profile](StripRate.md#scaling-limit), explains why the same two tips are decisive.

## Statement of the transition

Use the reduced quadrant near the upper tip as in StripRate. Put \(\lambda^2=i(1+s)(L-i\rho)/\rho,\ \arg\lambda\in[0,\pi/4]\), including zero by continuity, and let \(\tau=n\lambda/2\). For bounded \(\tau\), the pair of complex normal components, rescaled by \(n^\gamma r^{-n}\), satisfies
\[
 n^\gamma r^{-n}\,(N(P_n),N(Q_n)) =
 \left|\frac{\tau}{\sinh\tau}\right|^\gamma
 \mathcal A_e(P_0,Q_0)+o(1),\qquad e=n\bmod 2,
\tag{2}
\]
uniformly for the allowed seeds. Here \(\mathcal A_e\) is the corresponding rescaled limit at the exact tip for the same physical seed and parity. For use at nearby lifts choose the tube constant slightly smaller than the one giving the local tip result, so all compared seeds are in that neighborhood. The limit exists by [the tip calculation](QuaternionStrip.md#exact-transverse-asymptotic-at-the-tips) and is continuous by the uniform summable errors there. It vanishes as a pair precisely when the initial pair is planar. For unbounded \(|\tau|\to\infty\) near the tip the rescaled pair tends to zero. This compares the signed vectors themselves, even when one component vanishes.

## Expansion of the normal multiplier

Let \(z\) be one of the quaternion lift iterates, \(V=-L\exp z\), and \(u=a(p-\zeta)\) for the planar projection \(\zeta\) of \(z\), where \(a=(1+\bar p)/2\). Write \(h=d/(1+s)\), so \(1/a=1+i h\). The planar coordinates of \(z,V\) have linear terms
\[
 p-(1+i h)u,\qquad
 \bar p-(1-i h)u ,
\]
with the second having error \(O(|u|^2+|\lambda|^2+|N(z)|^2)\). The first-order changes in the sum of real parts and difference of imaginary parts are \(-2\Re u\) and \(-2h\Re u\). Thus for the exact multiplier \(A_L(z)=-L^2g(V)g(z)\), smooth near this configuration,
\[
 \log|A_L(z)|=2\log r-\gamma\Re u+
 O(|u|^2+|\lambda|^2+|N(z)|^2).
 \tag{3}
\]
This uses \((\log\mathop{\mathrm{sinc}}\nolimits)'(d)=\cot d-1/d\) and \(2(1+h(\cot d-1/d))=\gamma\). The phase of \(A_L\) is just \(-L^2/|L|^2\) since both gains are positive, also through the finite initial segment for small perturbations. A bounded number of terms outside this expansion causes no difficulty by continuity.

## Summing the profile

Let \(m\) count returns on one parity and use \(u_j\) for the corresponding projected coordinates in (3). For \(|m\lambda|\le C\), uniformly at all sufficiently large \(j\le m\), [StripRate (6)](StripRate.md#scaling-limit) and [the projection estimate](QuaternionStrip.md#a-local-projection-with-exponentially-decreasing-error) give
\[
 u_j=\lambda\coth(j\lambda)+O_C\big(\log(j+1)/j^2\big).
\tag{4}
\]
Indeed apply the scalar expansion at time \(j\), use \(u_*=\lambda+O(\lambda^2)\), and absorb the exponential projection error. A bounded index shift from the burn-in changes the main term by \(O_C(1/j^2)\) since \(z^2/\sinh^2 z\) is bounded in the compact sector. At \(\lambda=0\) the main term is \(1/j\).

Subtract the exact-tip log magnitudes from the nearby ones, at the same seed. The error terms from (3) and (4) are uniformly summable since \(|\lambda|\le C/j\), and their differences converge uniformly to zero for each fixed \(j\) by continuity on the compact set of seeds. A finite initial segment followed by a summable-tail bound therefore gives \(o(1)\) in the difference of their sums. With \(\tau=m\lambda\), the remaining sum is
\[
 -\gamma\Re\sum_{j=1}^m\left(\lambda\coth(j\lambda)-\frac1j\right)
 =-\gamma\log\left|\frac{\sinh\tau}{\tau}\right|+o(1).
\]
This is the uniform Riemann sum for \(\tau\coth(t\tau)-1/t\) on \([0,1]\), using the removable value at zero. Taking its real part integrates the derivative of the log modulus. The phase drift through \(m\) returns is \(O(m|\lambda|^2)=o(1)\). The initial normal factors \(N(z_1)=LN(Q_0)\), \(N(z_2)=-L^2g(-LP_0)N(P_0)\), and the physical final factors \(g(z_n)\), \(L^{-1}\) vary continuously with the indicated limits. Comparing multiplier products before multiplying by initial normal components avoids dividing by an unobserved or zero contribution. This proves (2), since either physical slot involves \(m=n/2+O(1)\).

## Uniform upper bound and its sharpness

For a sequence approaching the tip with \(m|\lambda|\to\infty\), split at \(J=\lceil1/|\lambda|\rceil\) returns. The bounded-profile estimate up to \(J\) gives a bound \(C r^{2J}J^{-\gamma}\) for the lifted normal. After \(J\), [StripRate (5)](StripRate.md#entering-a-neighborhood-on-the-right-time-scale) and the exponentially accurate projection show
\[
 |z_{2j+e}-z_*|\le C|\lambda|e^{-c j|\lambda|}+Cq^j .
\]
Here \(z_*\) is the exact planar fixed point, \(0<q<1\), and constants absorb bounded time shifts. In particular the sum over \(j\ge J\) is bounded uniformly. By smoothness the remaining log multipliers can be replaced by their value at \(z_*\) with bounded total cost. There (3) and \(u_*=\lambda+O(\lambda^2)\) give an upper bound \(2\log r-c'|\lambda|\), since \(\Re\lambda\ge|\lambda|/\sqrt2\). Hence after rescaling the tail is bounded by \(C(m|\lambda|)^\gamma e^{-c'm|\lambda|}\), which tends to zero.

Away from the tips the [universal bound](NormalMaximum.md) is strict. On bounded compact parameter sets away from the tips and zero the selected planar fixed point and the normal multiplier vary continuously. The [uniform geometric convergence](QuaternionStrip.md#the-rest-of-the-strip) then puts the normal multiplier magnitude strictly below \(r^2\) with a uniform margin after bounded burn-in. At small \(|L|\) or large \(\Re L\) the direct contraction bounds in QuaternionStrip are already better, choosing the large threshold sufficiently far out. This proves uniform negligibility after rescaling on the rest of the strip.

The transition factor in (2) is at most one, strictly below one off zero. For \(\tau=X+iY,\ X\ge |Y|\), use \(\sinh^2 X\ge X^2+X^4/3\), strict for \(X>0\), and \(\sin^2 Y\ge Y^2-Y^4/3\). The second estimate follows from \(\cos t\le1-t^2/2+t^4/24\) by integration or twice differentiating the difference. These inequalities give \(|\sinh\tau|\ge|\tau|\). Taking a fixed allowed off-plane seed at the tip supplies the positive lower bound for both parities and proves (1).

## Distinguishing a change of seed from a change of lift

All the preceding results concern the original complex \(L\), or a rotation of that plane. For an arbitrary quaternion lift \(\mathcal L\), simultaneous conjugation by a unit quaternion rotates it to \(\Re\mathcal L+i|\Im\mathcal L|\) and preserves the unperturbed cap and all norms. Therefore the sharp closed region of the form \(|\Im\mathcal L|\le c\) giving fixed-pair convergence for every lift is obtained at \(c=\rho\), by [strip sharpness](StripResults.md#why-the-strip-is-optimal). The directions normal to the plane must be measured relative to the rotated complex slice. At a real lift that slice may be chosen arbitrarily.

In particular a **seed** perturbation at \(i\rho\) within the proven ball retains the \(1/n\) asymptotic. A **lift** perturbation \(i\rho+t j\), even arbitrarily small, has \(|\Im\mathcal L|=\sqrt{\rho^2+t^2}>\rho\) for \(t\ne0\). For the original marked seed all but at most countably many such \(t\) fail to converge to a fixed pair, by the centerline finite-landing obstruction. This distinction is important for interpreting a signed trial where the lift itself is changed.
