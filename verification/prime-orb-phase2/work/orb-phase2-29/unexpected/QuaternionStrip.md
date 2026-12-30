# Stability of the marked cap for genuine quaternion perturbations

**Written theorem conditional only on the [certified scalar disk result](MarkedStrip.md).** Use the original left multiplication
\[
 (P_{n+1},Q_{n+1})=(\exp(LQ_n),\exp(-LP_n)),\qquad P_n,Q_n\in\mathbb H,
 \quad L\in\mathbb C,\quad|\Im L|\le\rho .
\]
Write \(d=\cos d,\ 0<d<1,\ s=\sin d,\ \rho=e^{-s},\ p=s+i d\). There exists an absolute \(\epsilon>0\) such that every seed in the tube
\[
 \max(|P_0-1|,|Q_0-1|)\le \frac{\epsilon}{1+|L|}
 \tag{1}
\]
converges to the selected **planar** fixed pair. Normal components decay uniformly exponentially for \(n\ge2\). With \(E_n\) the larger of the two physical quaternion errors, the sharp uniform bound from [StripRate](StripRate.md) persists,
\[
 \lim_{n\to\infty}n\sup_{\text{tube }(1)}E_n
 =4e^s/|1+\bar p|.
\]
The worst leading constant is attained asymptotically exactly for sequences of parameters at distance \(o(n^{-2})\) from the nearest tip, irrespective of how the allowed seeds vary. The full transition profile in (7) of StripRate also persists. For large real part the shrinkage in (1) is necessary, with an explicit [sharp radius through the first exponentially small correction](BasinRadius.md).

At the tips we additionally obtain the exact nonzero transverse decay up to a seed-dependent constant,
\[
 \boxed{\quad (\tan d)^n\, n^{-2/[s(1+s)]} .\quad}
 \tag{2}
\]
Each parity follows one of the two initial normal components, as specified below. These results concern perturbations of the marked pair.

## Normal coordinates for the lifted return

Write \(z=\zeta+\eta j\), with \(\zeta,\eta\) complex, so \(N(z)=\eta=z_j+i z_k\) is exactly the [Spire normal](../../../../liu-cylinder/DottieWords.lean#L52). Let \(g(z)=e^{\Re z}\mathop{\mathrm{sinc}}\nolimits|\Im z|\), using \(\mathop{\mathrm{sinc}}\nolimits(0)=1\). The Lean expression uses division with value zero at a zero argument. The normal identity is unchanged there because it multiplies a vanishing normal.

As in [BasinRadius](BasinRadius.md#scalar-two-step-variables-including-quaternion-seeds), follow both parities from \(z_1=LQ_0,\ z_2=L\exp(-LP_0)\), with \(z_{n+2}=F_L(z_n)\), \(F_L(z)=L\exp(-L\exp z)\). Then \(P_n=\exp z_n,\ Q_n=L^{-1}z_{n+1}\) for \(n\ge1,\ L\ne0\). Set \(V=-L\exp z\). The exact identity
\[
 N(F_L(z))=-L^2 g(V)g(z)\,N(z)
 \tag{3}
\]
follows from \(N(\exp z)=g(z)N(z)\) and \(N(Lz)=L N(z)\). The planar correction made by turning on \(\eta\) is \(O(|\eta|^2)\) uniformly on compact parameter and state sets. Indeed the projection is smooth and unchanged by conjugating by \(i\), which reverses \(\eta\). At a planar point the differential preserves the planar and normal subspaces. Its normal norm is at most the absolute planar derivative, since \(|\mathop{\mathrm{sinc}}\nolimits|\le1\).

At \(L=i\rho,z=p\) we have \(V=\bar p\). The planar derivative is one but (3) gives the strict normal multiplier \((s/d)^2<1\), agreeing with the [existing gain calculation](../../../../liu-cylinder/DottieGain.lean#L71). This strict inequality makes the nonlinear comparison possible.

## A local projection with exponentially decreasing error

By conjugation with \(j\) and by swapping slots we may take the reduced quadrant \(x=\Re L\ge0,\ 0\le y=\Im L\le\rho\). Near the upper tip let \(f_L=F_L|_{\mathbb C}\). Fix \(q\) with \((s/d)^2<q<1\). Work in a small product neighborhood \(|\zeta-p|,|\eta|\le2r\) and with \(L\) sufficiently near the tip, so (3) contracts the normal by at most \(q\). The true update has the form
\[
 \zeta'=f_L(\zeta)+B_L(\zeta,\eta),\qquad \eta'=A_L(\zeta,\eta)\eta,
 \qquad |B_L|\le C|\eta|^2,\quad |A_L|\le q.
\]
We first extend this local model, then verify its trajectories stay where it equals the original map. Extend the planar map by
\[
 \widetilde f_L(\zeta)=\zeta+\chi(\zeta)(f_L(\zeta)-\zeta),
\]
where the smooth cutoff is one on \(|\zeta-p|\le r\), zero for \(|\zeta-p|\ge2r\), takes values in \([0,1]\), and has derivative bounded by \(C/r\). The Lipschitz norm of the added term is \(O(r+|L-i\rho|/r)\) since at the tip \(f(p)=p,\ f'(p)=1\). Choose \(r\) small and then the parameter range small. We obtain a globally invertible planar map with inverse Lipschitz bound \(K\) satisfying \(K q^2<1\). This follows by solving for each preimage by contraction of the perturbation of the identity. Multiply both corrections \(B_L,A_L\) by cutoffs in \(\zeta,\eta\) with analogous radii, extending by zero. The displayed bounds remain true everywhere.

For the extended iterates \(|\eta_j|\le q^j|\eta_0|\) where \(j\) now counts scalar returns after entering this neighborhood. The sequence \(\widetilde f_L^{-j}(\zeta_j)\) converges to a planar point \(v\), since each successive difference is at most \(CK^{j+1}q^{2j}|\eta_0|^2\). More generally at any time \(l\), telescope \(\widetilde f_L^{-(j-l)}(\zeta_j)\) for \(j\ge l\) to obtain
\[
 |\zeta_l-\widetilde f_L^l(v)|\le \frac{CK}{1-Kq^2}q^{2l}|\eta_0|^2.
 \tag{4}
\]
In particular the change of starting projection is quadratic in its initial normal magnitude.

## Ensuring the projection applies to the real trajectories

The scalar estimates in [StripRate](StripRate.md#entering-a-neighborhood-on-the-right-time-scale) hold uniformly for **all** planar seeds in a fixed compact subset of the disk \(D\) near \(L=i\rho\). The only initial bounds used are a positive lower bound for the real part and an upper bound for the modulus of the initial half-plane coordinate. In particular the distance to the selected scalar fixed point is uniformly \(O(1/(j+1))\). This follows before the transition from (4) there and \(|u_*|=O(|\lambda|)\), and after it from (5) there. The fixed point tends to \(p\).

Choose a finite scalar time \(J_0\) at each parity on the exact tip cap so that its entire subsequent planar trajectory is inside \(|\zeta-p|<r/4\). That point is interior to \(D\). Take a small closed planar neighborhood there inside \(D\). Its entire sufficiently late tail lies in \(|\zeta-p|<r/2\) for all sufficiently close strip parameters by the preceding uniform estimate. For the finitely many other steps shrink the neighborhood and parameter range by continuity. Thus the true planar map agrees with its extension throughout those trajectories.

Now start the actual perturbed quaternion pair near \((1,1)\). Continuity of the same finite burn-in puts its two projected starting points strictly inside the smaller neighborhoods and makes the starting normals arbitrarily small. Equation (4) at \(l=0\) ensures the shadow points \(v\) still lie inside the chosen planar neighborhoods. Equation (4) at all later times keeps the extended projected iterates inside radius \(r\). The normal components stay within radius \(r\) by contraction. This closes the comparison with the original map, and proves uniform exponential decrease of the normal components locally. The discarded finite times can be absorbed into constants.

The scalar transition law and the sharp worst constant now pass to these quaternion seeds by (4). Specifically each parity has its own planar shadow. The estimates in (6) of StripRate are uniform in the two compact sets of possible shadows. Shifting either time by a bounded number of scalar returns changes the bounded transition parameter by \(O(1/n)\), and the exponentially small normal errors do not affect the leading \(1/n\) term. Passing to \(P_n\) and \(Q_n\) uses bounded differentials on these local compact sets. This argument does not require matching the two shadows to one original planar cap.

## The rest of the strip

On bounded closed parameter sets away from the tips and zero, the selected scalar fixed point varies continuously by [the disk proof](MarkedStrip.md#convergence) and has planar multiplier of modulus below one. The normal norm is no larger, so the full quaternion return contracts locally on a ball about that point. Both marked seeds eventually enter the ball. The same holds with a common contraction bound and a common physical perturbation radius on a parameter neighborhood, by continuity. A finite cover gives uniform constants on compact sets. Near zero use the physical pair directly. For instance if \(|L|\le1/4\), the ball \(\max(|P|,|Q|)\le2\) maps inside itself with Lipschitz bound \(e^{1/2}/4<1\).

For \(x\) sufficiently large use (2) of [BasinRadius](BasinRadius.md#scalar-two-step-variables-including-quaternion-seeds). Condition (1) with \(\epsilon\) small ensures both \(|z_2|\le |L|e^{-x+\epsilon}\) and \(|z_3|=|F_L(LQ_0)|\le |L|\exp(-c_0|L|e^x)\) with an absolute \(c_0>0\), since the angle stays uniformly below \(\pi/2\). Both fall in the radius-\(1/10\) contracting ball with a uniform geometric rate. The physical reconstruction for \(n\ge2\) is uniformly Lipschitz there. This starting index matters because \(\exp(LQ_0)\) at step one can be huge. Combining the regions gives (1) with an absolute positive \(\epsilon\), the global rate and the maximizing-sequence characterization.

## Exact transverse asymptotic at the tips

At \(L=i\rho\), after either parity has made \(j\) returns, (4) and the Cayley expansion in [MarkedStrip](MarkedStrip.md#convergence) give
\[
 z_{2j+e}=p-\frac{1+i h}{j}+O\!\left(\frac{\log(j+1)}{j^2}\right),
 \qquad h=\frac d{1+s},\quad e=0,1.
\]
Indeed \(2/(1+\bar p)=1+i h\). Since \(\bar p(1+i h)=1-i h\), the intermediate \(V=-L\exp z_{2j+e}\) has the conjugate expansion. Therefore
\[
 \log g(z_{2j+e})=\log g(p)-\frac{1+h(\cot d-1/d)}{j}
       +O\!\left(\frac{\log(j+1)}{j^2}\right),\qquad
 1+h(\cot d-1/d)=\frac{1}{s(1+s)} .
\]
The same holds for \(V\). Both factors are positive in the local neighborhood. Along the unperturbed tip cap all prior imaginary radii in these factors are also below \(\pi\), since the conjugate centerline sector lies between angles zero and \(d\) by the centerline analysis. The analogous initial factor at \(-LP_0\) has radius \(\rho\) on the cap. Shrink the seed radius for the finite burn-in if needed. Thus no factor changes sign or vanishes.

Using (3), summing the logarithms and using convergence of \(\sum (\log(j+1))/j^2\) shows that \(N(z_{2j+e})\) divided by
\[
 (\tan d)^{2j}\, j^{-2/[s(1+s)]}
\]
has a finite vector limit, a **strictly positive scalar multiple** of \(N(z_1)=i\rho N(Q_0)\) on the odd parity or \(N(z_2)=\rho^2 g(-LP_0)N(P_0)\) on the even parity. A zero initial component stays identically zero along its parity. For the physical state use \(N(P_n)=g(z_n)N(z_n)\) and \(N(Q_n)=L^{-1}N(z_{n+1})\), proving (2). The lower tip follows by conjugation. This refines the limiting normal multiplier by a summable-remainder calculation.
