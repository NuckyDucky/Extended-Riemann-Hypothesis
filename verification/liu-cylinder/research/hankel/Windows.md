# Which upper bound does the cylinder need?

The [original window condition](../../../../validation/prime-cylinder/AllFieldGreenRanks.lean#L25) has a finite expression in the quaternion rows, a second expression in Liu's carry form and a third in the Newton diagonals. These identities leave the size of the comparison open. The older theorem deriving all-field ERH from that hypothesis stays in the historical development.

## The adjacent moments

Put $A=Q_t(p)$, $B=Q_{t+1}(p)$ and $C=Q_{t+2}(p)$ in [SquareAdjacent](SquareAdjacent.lean). Paint the coefficients before either finite sum using the form and dual numbers from [LiuOpeningCarry](../../early/LiuOpeningCarry.lean). For $u=p$, $v=Xp$ and $\varepsilon^2=0$, [raw_jet](SquareCarryRaw.lean) reads

$$
F(u+\varepsilon s v)=A+2\varepsilon sB,\qquad F(sv)=s^2C.
$$

Take $s=B$ and cap $\eta=A+2AC$. The two inputs of `two_caps` become $A\le\eta$ and $A+2B^2\le\eta$. The second implies the first and is exactly $B^2\le AC$. Conversely the conclusion of `two_caps` at $a=b=Z=1$ recovers the second input. [prices_iff](SquareCarry.lean) proves this without signs or division. The cap for some shift of each real polynomial on the actual field coefficients is equivalent to the field statement via [field_iff_upper](SquareCarry.lean) and [field_iff_minors](SquareConverse.lean). In particular, the earlier separate scalar sign hypothesis is unnecessary for this test.

On a Gaussian prime set [gaussian_increment](SquareCarryGaussian.lean) instead gives total excess and nonsplit excess. [retained_iff](SquareCarryGaussian.lean) proves that the split correction in [exponential_with_split](../../LiuAverageField.lean) cancels from both sides pointwise. Its remaining inequality controls total mass. The [signed estimate at 23](../../LiuAverageHeight.lean) treats the quadratic subfield, with each fixed multiplier chosen before the small mesh parameter.

## The historical positive area

[AllWindows](CylinderRankSelector.lean) retains the original Galois fields containing a primitive twelfth root of unity and admitting an embedding of the discriminant $-23$ splitting field. For each such field $L$ and each $0<\kappa<1/2$ choose one $\delta>0$. After every start $U_0$, choose $U\ge\max(0,U_0)$ and put $V=(1+\delta)U$. The same window must pass all tests below.

[The finite definitions](CylinderRankData.lean) preserve the clipped endpoints. In cell $m$ write $C_m=m-\lfloor m/2\rfloor$, and let $B_m$ be $[L:\mathbb Q]$ times the sum of $\log p$ over completely split primes in $(m/2,m]$. With the original [three-entry probe](../LiuPaintMatched.lean) denoted by $\rho$, put $X_m=\rho(\sqrt{C_m}+\sqrt{B_m})$ and $Y_m=\rho(\sqrt{C_m}-\sqrt{B_m})$. [CylinderRankPaint](CylinderRankPaint.lean) proves

$$
-\langle X_m,T Y_m\rangle
=\langle D X_m,D Y_m\rangle
=9(\operatorname{matched}-\operatorname{independent})
=18(C_m-B_m),\qquad
(C_m-B_m)_+=X_m(0)Y_m(0)/16.
$$

These are arithmetic inputs to the earlier rows. The analytic inputs to [field_iff_matched](../LiuPaintMatched.lean) instead use a Taylor polynomial and its derivative. With the arithmetic inputs, alignment means $C_m\ge B_m$. The size of that deficit matters.

With clipped weights $w_m$, the exact bound $\sum_m w_m(C_m-B_m)_+\le E=e^{\kappa U}$ holds [if and only if](CylinderRankBudget.lean) for every subset $S$ of the chosen cells

$$
R_S=\sum_{m\in S}w_m C_m\ \le\ E+d\sum_{p\text{ split}}h_S(p),\quad
h_S(p)=\log p\sum_{\substack{m\in S\\p\le m<2p}} w_m,\qquad d=[L:\mathbb Q].
$$

The subset containing exactly the deficit cells gives the reverse implication. [old_split_iff](CylinderRankPrime.lean) identifies the two definitions of complete splitting for every prime. [The finite exchange](CylinderRankPulse.lean) and [the polynomial selector](CylinderRankSelector.lean) use a single cutoff $W=\lceil e^V\rceil$ and, given a generator, a single product of its polynomial values for every subset of a late window.

Let $T_S$ and $N_S$ be the total and nonsplit sums of $h_S$. [The carry form](CylinderRankCarry.lean) has inputs $d(T_S-R_S)$ and $dN_S-(d-1)R_S$. Their difference, second minus first, is the signed deficit. The second input must be at most the **actual first input plus $E$**, on the same subset. A common absolute upper estimate for both would leave their difference uncontrolled.

## Newton diagonals

For each fixed $a$ and integer $t>0$, the Newton orders are $j_k=3(k+1)t-1$. On the finite prime set through $W$, [interpolation before squaring](CylinderRankNewton.lean) uses sites $(\log p)^{3t}$ to recover $\sqrt{h_S(p)}$. [The equivalent mixed test](CylinderRankMixed.lean) squares the result. In particular a nonnegative mixture of separate untruncated diagonal energies that vanishes at 2 would vanish everywhere.

[Interpolation after squaring](CylinderRankSigned.lean) uses sites $(\log p)^{6t}$. For the polynomial $P$ with values $h_S(p)e^{a\log p}/(\log p)^{6t}$ the same reading is

$$
\sum_k [X^k]P\,(j_k!)^2\,\operatorname{discreteGram}(L,B,W,a,j_k).
$$

Any fixed initial prime cutoff $B$ is allowed on sufficiently late windows. Negative coefficients require upper estimates when bounding this expression from below. [local_gram](LiuNewtonCylinder.lean) gives lower comparisons at a local radius with a common stride and cutoff for each requested list length. The interpolated comparison uses signed coefficients, the window's own cutoff and all subsets simultaneously. No bound on interpolation cost is assumed.
