# Quaternion tube and normal rate

**Independent written review.** [QuaternionResults](../unexpected/QuaternionResults.md) and the four linked proofs check out. [BasinCheck.py](../unexpected/BasinCheck.py) reproduced the full floating-point log. This is a consistency check. The global proof uses the earlier [integer disk certificate review](Strip.md) and [uniform scalar estimate](StripRate.md), with no new Lean run.

- [NormalMaximum](../unexpected/NormalMaximum.md) matches [DottieWords](../../../../liu-cylinder/DottieWords.lean#L53) and [DottieGain](../../../../liu-cylinder/DottieGain.lean#L43). Extending sinc to one at zero gives the correct differential. The zero-argument Lean identity is multiplied by zero. The concavity, chord and completing-square bounds hold throughout both ranges of \(a\), with equality only at \(t=\pm d\). The one-step conclusion is for the spectral radius.
- [QuaternionStrip](../unexpected/QuaternionStrip.md) tracks \(z_1=LQ_0,\ z_2=L\exp(-LP_0)\), separately. The correction to the planar projection is quadratic by conjugation symmetry. The globally extended near-tip map has inverse Lipschitz constant arbitrarily close to one and one can fix \(Kq^2<1\). Telescoping from each time gives the stated error without forward amplification. Compact neighborhoods of the two finite entrance points give a uniform choice of the true physical seed radius. Both earlier sinc factors on the exact tip cap are positive already from \(|\Im z|\le0.86,\ |-Le^z|\le0.51e^{1.11}<\pi\) in the disk. This persists on the finite initial segment for small perturbations.
- [NormalProfile](../unexpected/NormalProfile.md) has the right exponent. In the two real-part increments the terms in \(\Im u\) cancel. They also cancel in the signed difference of imaginary increments because the two arguments are near \(d,-d\). This yields \(-2[1+h(\cot d-1/d)]\Re u=-\gamma\Re u\). The bounded-profile remainder is uniformly summable and comparison with the same exact-tip seed is continuous before multiplying by its possibly zero initial normal. The phase drift is \(O(m|\lambda|^2)\) on this scale. After \(J=\lceil1/|\lambda|\rceil\), the geometric tail \(O(|\lambda|e^{-c j|\lambda|}+q^j)\) has bounded total cost in log magnitudes. The fixed-point multiplier loses a strict multiple of \(|\lambda|\) per return. Compactness away from the tips, the physical map near zero, and the contracting ball at infinity provide the required strict margins. Uniform decay is for sufficiently late times, since the first physical iterate can be arbitrarily large.
- [BasinRadius](../unexpected/BasinRadius.md) uses the physical norm correctly. The initial displacement in \(z_1\) is exactly \(X|Q_0-1|\). For physical radii below \(2/X\), \(z_2\) has size at most \(Xe^{-x+2}\), so only the first seed limits the guarantee. The angular estimate has a uniform quadratic remainder after minimizing in the real displacement. The intermediate and outer nearest-winding logarithms give the signs \(-B/X\) at the inner scale and \(-[B+B/(Xd_0)]/(Xe^x)\) at the outer scale, respectively. The off-plane upper bound uses a true saddle when \(y\ne0\) and rotation when \(y=0\). The real-lift normal multiplier there has modulus one. The stable-sequence contraction needs no uniform gap as \(y\to0\). In both cases the limiting two-cycle excludes convergence to any fixed pair.

The tube theorem is existential in \(\epsilon\). Numerical sample radii give no certified value. Any uniform choice necessarily satisfies \(\epsilon\le\pi/2-\rho\), by taking the large-\(x\) limit of \((1+|L|)R(L)\) at \(y=\rho\).

## Exact leading coefficient for the uniform normal supremum

An additional consequence sharpens the two-sided order in NormalProfile. Fix any sufficiently small allowed \(\epsilon>0\). At \(L=i\rho\), write \(Jq=j q(-j)\) and \(R_+(q)=\exp(i\rho Jq)\). In coordinates \((P,JQ)\) the update is \((a,b)\mapsto(R_+(b),R_+(a))\). Conjugation preserves normal magnitude. For \(q\) in the closed physical ball \(B_\epsilon=\{|q-1|\le\epsilon/(1+\rho)\}\), put \(u_l=i\rho J R_+^l(q)\), \(g(u)=e^{\Re u}\mathop{\mathrm{sinc}}\nolimits|\Im u|\), and
\[
 A(q)=\frac{\rho g(u_0)}{r}
 \prod_{l=1}^\infty
 \left[\frac{\rho g(u_l)}{r}\left(1+\frac1l\right)^\gamma\right].
\]
Both parities of \(u_l\) are actual upper-tip lifted arguments by starting with \((P_0,JQ_0)=(q,q)\). The tip expansion gives \(\log(\rho g(u_l)/r)=-\gamma/l+O(\log(l+1)/l^2)\) uniformly. Thus the product is positive and continuous, and
\[
 n^\gamma r^{-n}|N(R_+^n(q))|\ \longrightarrow\ |N(q)|\,A(q)
\]
uniformly on this ball. The two physical orientations swap at odd times but their maximum is unchanged. Therefore
\[
 \boxed{\lim_{n\to\infty} n^\gamma r^{-n}\sup_{\rm tube} D_n
 =\max_{q\in B_\epsilon}|N(q)|\,A(q)>0.}
\]
For the upper bound use the profile factor \(|\tau/\sinh\tau|^\gamma\le1\) and uniform negligibility outside the transition. Passing to a subsequence of physical seeds as the lift approaches a tip gives a limit in the closed tip ball, even though the permitted radii vary. The lower bound follows by using a maximizing seed at the tip. For asymptotic equality the lift must be \(o(n^{-2})\) from a tip and the larger limiting amplitude of the two reduced seeds must approach this maximum. These conditions also suffice. As \(\epsilon\downarrow0\), the coefficient is asymptotic to \(\epsilon A(1)/(1+\rho)\) by continuity and taking a purely normal displacement.
