# The sharp radius of the marked quaternion basin along the strip

**Written theorem.** Consider the [ordered left step](../../../../liu-cylinder/DottieCircle.lean#L99) on two real quaternions
\[
(P,Q)\longmapsto (\exp(LQ),\exp(-LP)),\qquad L=x+iy,\quad |y|\le\rho.
\]
The lift acts on the left in a fixed complex plane. Use the physical initial distance \(\max(|P_0-1|,|Q_0-1|)\). Let \(R(L)\) be the supremal open-ball radius guaranteeing convergence to the same pair as the [marked cap](MarkedStrip.md). For \(x\to+\infty\) set
\[
X=|L|,\quad \theta=|\arg L|,\quad d_0=\pi/2-\theta,\quad
d_1=d_0-|y|,\quad B=\log(X/d_0).
\]
Uniformly over the entire strip,
\[
\boxed{\displaystyle
 X R(L)=d_1-\frac{e^{-x}}{X}
 \left[B+\frac{B}{X d_0}+O\!\left(\frac{\log^2 X}{X^2}\right)\right].}
\tag{1}
\]
The same asymptotic holds if convergence to **any** single fixed pair is demanded. It also holds if the initial perturbations in both slots must have nonzero components perpendicular to the chosen complex plane. The counterexamples converge to a genuine two-cycle. In particular no positive physical ball around \((1,1)\) works uniformly over the unbounded strip. For large negative \(x\), swap slots and replace \(L\) by \(-L\).

The first scale \(d_1\) comes from the sign of the real part in the next exponential. The exponentially small correction comes from the distance to another fixed point on the inner scale. Here is a direct proof.

## Scalar two-step variables, including quaternion seeds

By quaternion conjugation with \(j\) we may take \(y\ge0\) and \(\arg L=\theta\). For \(L\ne0\) define
\[
z_1=LQ_0,\quad z_2=L\exp(-LP_0),\quad
z_{n+2}=F(z_n),\qquad F(z)=L\exp(-L\exp z).
\]
Associativity gives \(P_n=\exp z_n,\ Q_n=L^{-1}z_{n+1}\) for \(n\ge1\). This is an identity for arbitrary quaternion seeds, with no commutation or logarithm choice. The two parities evolve independently.

For \(z=u+v\), \(v\) purely imaginary of norm \(r\le\pi/2\), the ordinary formula for the quaternion exponential gives
\[
\Re(L\exp z)=e^u\left(x\cos r-y\,v_i\frac{\sin r}{r}\right)
\ \ge\ X e^u\cos(\theta+r),
\qquad |F(z)|=X e^{-\Re(L\exp z)}.
\tag{2}
\]
Use the continuous value of sinc. In particular the closed ball \(|z|\le1/10\) maps strictly inside itself for all sufficiently large \(x\), and the map contracts there. Indeed the differential of the exponential has norm at most \(e^{\Re z}\), either by radial and angular differentiation or by differentiating its series in the form \(\int_0^1 e^{(1-t)z}h e^{tz}\,dt\). The chain rule gives a bound \(X^2e^{1/10}e^{-X/2}\) on this ball. Its fixed point \(w_c\) is planar by iteration from zero. Both marked seeds enter, since \(|z_2|=Xe^{-x}\) and \(|F(L)|\le X\exp(-Xe^x\cos(\theta+y))\).

Let \(\mathcal B\) consist of all \(z\) eventually entering the open small ball. It is open and completely invariant under \(F\). All points in it tend to \(w_c\), and convergence to \(w_c\) implies eventual entry.

## The angular estimate

For either center \(z_c=0\) or \(L\), let \(a_0=\Re z_c,\ b_0=\Im_i z_c\), \(d=d_0-b_0\). Both \(d\)'s are uniformly bounded away from zero. For a displacement of length \(d-\delta\), \(0\le\delta\le d\), write \(a\) for its real part. The imaginary norm of the perturbed point is at most \(b_0+\sqrt{(d-\delta)^2-a^2}\), so (2) gives
\[
\frac{\Re(L\exp z)}{X e^{a_0}}
\ge e^a\sin\big(d-\sqrt{(d-\delta)^2-a^2}\big)
\ge c_0(\delta+a^2)
\tag{3}
\]
for some absolute \(c_0>0\). Indeed the angle is in \([0,\pi/2]\) and at least \(\delta+a^2/\pi\). We also have, uniformly as \(\delta\to0\),
\[
 \frac{\Re(L\exp z)}{X e^{a_0}}\ge\delta-O(\delta^2).
\tag{4}
\]
For \(a^2\ge\delta/c_0\) use (3). Otherwise use the sine at \(\delta+a^2/\pi\), replace it by its argument up to \(O(\delta^3)\) and use \(e^a\ge1+a\). For small \(\delta\) this gives at least \(\delta-|a|\delta+a^2/(2\pi)-O(\delta^3)\), which proves (4). This optimization matters for a uniform error term in (1).

## A second planar fixed point and its nearest scale

Use the principal complex logarithm \(\mathrm{Log}\), and choose \(k\) nearest to \(X/(2\pi)\). In the closed complex disk of radius \(1/4\) about \(i d_0\), the map
\[
 w\longmapsto\mathrm{Log}\big((2\pi i k-\mathrm{Log}(w/L))/L\big)
\]
is well defined for large \(x\). Both logarithm arguments have arguments close to \(\pi/2\) within a fixed interval avoiding the cut. The map is \(i d_0+O((\log X)/X)\), uniformly on this disk, and its derivative is \(-1/[w(2\pi i k-\mathrm{Log}(w/L))]=O(1/X)\). There is thus a unique fixed point \(w_h\) in the disk, and \(F(w_h)=w_h\) by exponentiation.

Put \(B_h=\log(X/|w_h|)\). The identity
\[
 L e^{w_h}=2\pi i k-\mathrm{Log}(w_h/L)=B_h+i(X+O(1))
\]
gives \(\Re w_h=O(1/X)\) and \(\Im w_h=d_0-\arctan(B_h/(X+O(1)))\). Initially \(B_h=B+O((\log X)/X)\), so
\[
 |w_h|=d_0-B/X+O(\log X/X^2).
\tag{5}
\]
It is distinct from \(w_c\).

Now let \(r=\mathop{\mathrm{dist}}\nolimits(0,\mathcal B^c)\). The exterior is nonempty by \(w_h\), closed, and the distance is attained. We have \(1/10\le r\le |w_h|<d_0\). At a nearest exterior point the next point still lies outside \(\mathcal B\), so \(\Re(L\exp z)\le\log(X/r)\). By (3) at center zero, \(d_0-r=O((\log X)/X)\). Feeding this back into (4) gives together with (5)
\[
r=d_0-B/X+O(\log^2 X/X^2),\qquad
\log(X/r)=B+\frac{B}{X d_0}+O(\log^2 X/X^2).
\tag{6}
\]
The latter expansion holds also with \(r\) replaced by \(|w_h|\).

## Pull back to the physical cap

Set \(M=Xe^x\). Choose \(K\) nearest to \(M/(2\pi)\) and define the planar preimage
\[
 Z=\mathrm{Log}\big((2\pi iK-\mathrm{Log}(w_h/L))/L\big).
\]
Then \(F(Z)=w_h\), \(\Re Z=x+O(1/M)\) and \(\Im Z=d_0-B_h/M+O(\log X/M^2)\). Since \(d_1\) is bounded away from zero,
\[
 |Z-L|=d_1-B_h/M+O(\log X/M^2).
\tag{7}
\]
Taking \(P_0=1,\ Q_0=L^{-1}Z\) leaves the even scalar subsequence in the small basin and sends the odd one to \(w_h\). These two limits yield a genuine period-two physical limit, since the two limiting \(Q\) coordinates differ. Thus (7) is an upper bound for the scaled guaranteed radius.

In the opposite direction consider \(\max(|P_0-1|,|Q_0-1|)<2/X\). Then \(|z_2|\le Xe^{-x+2}<1/10\), so failure of convergence to the cap requires \(z_1\notin\mathcal B\), hence \(|F(z_1)|\ge r\). If \(|z_1-L|<d_1\), set \(\delta=d_1-|z_1-L|\). Now (3) at center \(L\) gives \(\delta=O(\log X/M)\) and (4) gives
\[
M\delta\le\log(X/r)+O(\log^2 X/M).
\]
This proves the lower bound in (1) for every quaternion perturbation by (6). The upper bound follows from (6) and (7). The argument only uses the large-\(x\) disk contraction, independently of the global strip certificate.

## The failure also occurs off the plane

At \(y=0\) rotate the preimage and fixed point from \(i\) to \(j\). The lift is real and commutes with this change of coordinates. The initial \(P_0\) can also be chosen off-plane arbitrarily near one since \(z_2\) is in the small basin.

For \(y>0\) the selected high-winding point \(w_h\) is a saddle. Write \(V=-Le^{w_h}\), \(v=\Im_i w_h,\ b=\Im_i V\). At a planar quaternion \(p\) the exponential differential acts on the plane by complex multiplication by \(e^p\) and on its normal plane by \(g(p)=e^{\Re p}\mathop{\mathrm{sinc}}\nolimits(\Im_i p)\). This follows by differentiating the exponential formula. Thus the planar multiplier of \(F\) has modulus \(|w_h V|\to\infty\), whereas the normal multiplier has modulus
\[
\begin{aligned}
X^2|g(w_h)g(V)|
&=\left|\frac{\sin v}{\sin(v+\theta)}
          \frac{\sin b}{\sin(b+\theta)}\right|\\
&=\left|\left(\cos\theta-\sin\theta\frac{\Re V}{b}\right)
         \left(\cos\theta-\sin\theta\frac{\Re w_h}{v}\right)\right|<1 .
\end{aligned}
\]
For the equality use \(V=-Le^{w_h}\) and \(w_h=Le^V\). For the strict sign, \((\Re V)/b=B_h/(X+O(1))\), whereas \((\Re w_h)/v=O(1/X)\). Both factors are positive for large \(x\), their two ratios sum to a positive quantity, and their product is \(o(1)\) **for the two ratios themselves**. Expanding the two factors yields a bound strictly below one for every \(0<\theta\le\arctan(\rho/x)\). This does not assert a uniform gap from one.

For completeness there are actual off-plane points converging to this saddle. Translate it to the origin in planar and normal coordinates \((p,q)\). The return takes the form
\[
(p,q)\longmapsto(Ap+f(p,q),B'q+g_1(p,q)),
\qquad |A|>1,\quad |B'|<1,
\]
with both remainders vanishing to second order. On a sufficiently small closed ball in the space of sequences tending to zero with supremum norm, prescribe a small nonzero initial normal component \(q_0\). Use the simultaneous assignment
\[
 \widetilde p_n=A^{-1}(p_{n+1}-f(p_n,q_n)),\quad
 \widetilde q_0=q_0,\quad
 \widetilde q_{n+1}=B'q_n+g_1(p_n,q_n).
\]
If each remainder has Lipschitz bound \(\eta\) in the coordinate maximum norm, the bound for this map is at most \(\max((1+\eta)/|A|,|B'|+\eta)<1\) after shrinking the ball. It preserves the ball by the same inequalities and \(|q_0|\) within its radius. A fixed sequence is a true orbit converging to the saddle. Such initial points can be taken arbitrarily close.

At the outer preimage \(Z\) the differential of \(F\) is invertible. The planar multiplier is nonzero. The two exponential arguments \(Z,-Le^Z\) have imaginary coordinates near \(d_0\) and equal to \(\arg(w_h/L)-2\pi K\), respectively, so both normal sinc factors are nonzero. By local inversion, the off-plane points just constructed lift to off-plane values of \(z_1\) arbitrarily near \(Z\), since the complex plane is forward invariant. Taking \(Q_0=L^{-1}z_1\) and any sufficiently near off-plane \(P_0\) yields the same period-two limit. This gives (7) as an infimum bound even with both perturbations required off-plane.
