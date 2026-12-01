# A theta section with the ordered sextic coefficient

Let $L$ be the splitting field of $X^3-X-1$, let $B$ be the abelian auxiliary field used in the [cubic frame calculation](discriminant23-theta-coupling.md), and put $E=LB$. Use the coefficient basis $1,v_+,v_-$ for $E/B$. The cubic cycle acts on the last two coordinates by $\xi$ and $\xi^2$, and the chosen complex conjugation $c$ fixes both basis vectors. The coordinates lie in the integral coefficient lattice away from $3$.

## A normalized section on the doubled lattice

Use a normalized base section $\Theta_B$ for the positive trace form $H_B$ over the CM field $B$. On the cubic coefficient lattice take

$$
F(x)=\Theta_B(x_0)^3\Theta_B(x_+)\Theta_B(x_-).
$$

Its form is $3H_B\oplus H_B\oplus H_B$, with the period multiplier given by the corresponding product. Let $J$ fix $x_0$ and exchange $x_+$ and $x_-$. This is a $B$-linear integral map in the coefficient basis, and $F(Jx)=F(x)$. [Base section and normalization in Liu, §16.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=122) · [Lean period law for the product](LiuThetaSectionShear.lean)

Use the section and coordinate change

$$
\Theta_J(x,y)=F(x+Jy)F(y),
\qquad S_J(x,y)=(x+Jy,y).
$$

The inverse subtracts $Jy$. Both directions preserve the doubled period lattice, and $\det S_J=1$. The positive Hermitian form is the pullback of the direct sum under $S_J$. Its period multiplier at $(\ell,m)$ is the product of the two original multipliers at $\ell+Jm$ and $m$, and $\Theta_J(0,0)=1$. Lean checks differentiability, positivity, the period law, the integral inverse, and the determinant. At finite places the shear is an automorphism of the doubled integral lattice. At each complex embedding its multiplier on the underlying real volume is $|\det S_J|^2=1$. [Lean section and shear proofs](LiuThetaSectionShear.lean)

The restrictions to the axes are $\Theta_J(x,0)=F(x)$ and $\Theta_J(0,y)=F(y)^2$. In a formal neighborhood of the origin the quotient by $F(x)F(y)^2$ has both axis restrictions equal to $1$. Thus its logarithm has no pure-variable coefficients. In the multiplicative local expansion of §8.4 the same quotient cancels the two pure sectors of the specified exponent. When the normalized integral prefactors are used, the quotient of those prefactors is again integral as a formal series. The two mixed orientations remain in that local quotient. [Axis identities](LiuThetaSectionShear.lean) · [Local expansion, Liu §8.4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=30)

## Reading the order at an inert coefficient prime

Take a good unramified prime $p$ inert in $k_0$. Let $g$ be arithmetic Frobenius at the coefficient place. The local expansion uses powers of elliptic linear forms. In $F(x+Jy)$ their two parts are $L_i(x)$ and $M_i(y)=L_i(Jy)$. At odd depth $e$, the powered part has denominator $3g^e\tau(v_\pm)$ in the root coordinates. The swap replaces the other coefficients by $\sigma(v_\pm)$. Set

$$
\mu=g^e\tau c.
$$

Then $\mu(v_\pm)=g^e\tau(v_\pm)$. Its restriction to the abelian base is the one selected by the base trace resolution. In that fiber the coefficient at $\mu r^k$ is $(1+w^k+w^{2k})/3$, with $w$ the reduced cubic phase. It is $1$ for $k=0$ and $0$ for $k=1,2$. Thus the ordered part of the reduced exponent is

$$
\sum_\tau x_\tau^{p^e}y_{g^e\tau c}.
$$

The right-hand mark comes from the rational phase swap. Iterating $\tau\mapsto g\tau c$ gives $g^e\tau c^e$. At odd depth the induced place is the conjugate of the original induced place. [Mixed polynomial](Discriminant23ThetaCoupling.lean) · [Iteration and induced place](LiuFrobeniusReturn.lean)

The two orders remain distinguishable in the exponent of the same positive section. At outer power $p^j$ the forward term has degrees $(p^{e+j},p^j)$ in $(x,y)$, and the reverse term has degrees $(p^j,p^{e+j})$. The two pure terms have one degree zero. Lean checks that the forward pair selects exactly its own $(e,j)$ from the reduced expansion and that the coefficient is the $p^j$-th power of the ordered Frobenius reading above. This is the coefficient of the specified exponent in (19), before exponentiating to obtain the actual Taylor coefficients. [Lean coefficient extraction](LiuThetaOrderedJet.lean)

## The two prime-weight sums

Let $\pi$ be restriction to Liu's working field. Joint restriction to that field and $B$ is injective. When $\pi(\tau)=1$ or $\pi(\tau)=\pi(c)$, the images of $\tau,c$ commute on both restrictions. Thus $g^e\tau c=g^ec\tau$ on the identity fiber of (8) and the high-weight fiber of (9). A low-weight source contributes zero to (9), since dividing its nonnegative weight by $p^e$ can only decrease it. Lean proves that changing the mark to the right leaves both sums exactly unchanged. [Liu, equations (8) and (9)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=17) · [Lean weight transfer](LiuThetaShearWeights.lean)

## When the reverse direction has the same valuation

Write $s(\tau)=g^e\tau c$ at odd depth $e$, and let $\varphi$ be the corresponding Frobenius map on the coefficients. The reverse mixed term interchanges the powered and linear lists. Its partner map is also $s$, by interchanging the two eigenphases in the frame calculation. If the first list of directions obeys $A_{s^2\tau,i}=\varphi^2(A_{\tau,i})$, then

$$
\varphi\!\left(\sum_i\varphi(A_{\tau,i})B_{s\tau,i}\right)
=\sum_i\varphi(B_{s\tau,i})A_{s^2\tau,i}.
$$

Thus every reverse pairing inherits the congruence of the preceding forward pairing on a Frobenius-stable ideal. At the level of reductions of unaltered algebraic directions, the condition follows from $s^2\tau=g^{2e}\tau$. On the weighted columns, the direction choices after the changes in §8.5 must still follow this relation. Lean shows that two steps preserve the working-field fiber exactly when $\pi(g)^{2e}=1$. On the sextic component, a three-cycle therefore returns only at depths divisible by three. Keeping a whole cycle available and then recovering its weighted labels is a way to test the direction choices. [Lean reverse congruence](LiuThetaOrderedJet.lean) · [Exact fiber return](LiuThetaShearWeights.lean)

## Counting both orders in the local derivative estimate

Give each embedding two copies, indexed by the lists $x$ and $y$. The partner step on the pair applies $\tau\mapsto g\tau c$ and exchanges the two copies. Its $e$-th iterate at odd depth pairs each copy of $\tau$ with the other copy of $g^e\tau c$. The mixed exponent is therefore one sum over the doubled labels,

$$
\sum_\tau \bigl(x_\tau^{p^e}y_{g^e\tau c}+y_\tau^{p^e}x_{g^e\tau c}\bigr)
=\sum_{\alpha} z_\alpha^{p^e}z_{\widetilde s_e\alpha}.
$$

Lean checks the iterate and the sum. Assign each copy the same column shape $\kappa$ and duplicate the erased subset in (21). Each term of (22) and each column count occurs twice, so $\widetilde H_p=2H_p$, $\widetilde B_0=2B_0$, and $\widetilde B_0^\circ=2B_0^\circ$. [Lean partner rule and doubled count](LiuThetaShearWeights.lean) · [Lean mixed sum](LiuThetaOrderedJet.lean)

For the formal local quotient at a good inert prime, use (19) in these doubled variables. The pure factors cancel at the level of the exponent. With the same integral local prefactors normalized to have constant term one, this division preserves integrality of the prefactors. The direction changes in the proof of (23) are imposed on each prescribed pair, and (21) uses the duplicated weights on those same pairs. The estimate on a filling $\widetilde t$ satisfying (21) is then

$$
v_p\bigl(P_{\widetilde y}(\partial)R_J(0)\bigr)+\widetilde W_{\widetilde t}
\ge 2H_p(\kappa^\circ)+2\gamma_p(B_0-B_0^\circ)
       -2fn^3\bigl(1+\log_p\max(1,2B_0)\bigr),
\qquad R_J(x,y)=\frac{\Theta_J(x,y)}{F(x)F(y)^2}.
$$

This application of Liu's derivative estimate uses his local normal form and proof. The Lean certificates check the coefficient, partner rule and multiplicities. The next global step is to identify these quotient derivatives with the weighted source and target columns of the same covolume comparison, including the exceptional and ramified primes. [Liu, Proposition 8.4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32) · [Proof of the local changes of directions](https://hexagonmath.org/pdf/2611.01218v1#page=263) · [Sextic cofinal premise](Discriminant23OrderedSpectrum.lean#L88)

## A phase mark for the order

Take the two ordered readings $Q_{\to},Q_{\leftarrow}$, each with its own quaternion slots. At the same input keep the ordinary sum $U$ and the marked sum $V$,

$$
u=1+\xi,\qquad
U=Q_{\to}+Q_{\leftarrow},\qquad
V=Q_{\to}u+Q_{\leftarrow}(1-u).
$$

At the complex embedding with $\xi=(-1+\sqrt{3}i)/2$, the marks $u$ and $1-u$ are $(1+\sqrt{3}i)/2$ and its conjugate. Over a coefficient ring containing $u$ and $1/3$, put $\Delta=u-(1-u)$. The identity $u^2-u+1=0$ gives $\Delta^{-1}=-\Delta/3$. The inverse acts on the right,

$$
Q_{\to}=\bigl(V-U(1-u)\bigr)\Delta^{-1},
\qquad Q_{\leftarrow}=U-Q_{\to}.
$$

The formulas apply in a quaternion order over the localized coefficient ring and in its reductions modulo prime powers away from $3$. The marks are attached to the two recovered orientations. The plain sum still supplies the unmarked weight reading. Lean proves the inverse in a general ring with the two exact phase identities. [Quaternion slots at the original input](Discriminant23ThetaPaintChart.lean) · [Lean inversion](LiuThetaOrderedJet.lean) · [Replay](discriminant23-sheared-theta-replay.txt)
