# One selected set of cells for the original prime cylinder

The [historical positive area](Windows.md) has a one-sided enclosure from finitely many derivatives of the Dedekind logarithmic derivative at two real points. The new reduction selects just one set of cells per window. It leaves the growth estimate on that selected set open.

## A signed estimate for a degree-one count

Fix a number field $L$, a positive integer stride $t$ and a rational prime $p\le W$. Write $b_m(a)=[z^m](-\zeta'_L/\zeta_L)(a-z)$ for $a>1$. Take the Lagrange polynomial $P_{p,W}$ at the distinct sites $(\log n)^{6t}$ for **all** integers $2\le n\le W$. Its values are one at $p$ and zero at every other site in that grid. Define
$$
F_{p,W}(a)=\frac{\sum_k [X^k]P_{p,W}\,m_k!\,b_{m_k}(a)}
{(\log p)^{6t}p^{-a}},\qquad m_k=6t(k+1)-1.
$$
These are the old Newton orders $2j_k+1$ with $j_k=3t(k+1)-1$. [The Euler sum](CylinderRankEuler.lean) includes all prime powers, with their actual residue degrees, also at ramified primes. An integer site at $p$ contributes exactly the [number of prime ideals with residue degree one](CylinderRankHit.lean), denoted $s_p$. For each integer above the grid, the sign of the Lagrange basis is $(-1)^{W-p}$ by [basis_sign](CylinderRankParity.lean). Consequently if $W-p$ is odd, [prime_bracket](CylinderRankBounds.lean) gives
$$
 F_{p,W}(a) \le s_p \le F_{p,W+1}(a).
$$
Their difference $d_{p,W}(a)=F_{p,W+1}(a)-F_{p,W}(a)$ comes only from sites above $W$. For $a\ge2$, [width_le](CylinderRankSqueeze.lean) gives
$$
0\le d_{p,W}(a)\le \exp\!\bigl(-(a-2)\log((W+1)/W)\bigr)d_{p,W}(2).
$$
One use of this estimate is exact recovery. [decode_singles](CylinderRankDecode.lean) chooses one common centre, switches the lower grid between $W$ and $W+1$ as needed, then floors the upper estimate to recover all $s_p$ through $W$. For every number field and every prime, [singles_iff](CylinderRankComplete.lean) proves $s_p=[L:\mathbb Q]$ if and only if $p$ splits completely.

## A uniform error on the whole window

Now take $W=2\lceil e^V\rceil$ and $U\ge4$. The kernel $h_S$ from [Windows](Windows.md) vanishes at 2, so all contributing primes have the same parity. Write $I$ for all cells of $[U,V]$, $H=\sum_{p\le\lceil e^V\rceil}h_I(p)$ and $D=\sum_{p\le W}|d_{p,W}(2)|$. The common real centre is
$$
a=2+\frac{\log((1+D)(1+H))}{\log((W+1)/W)}.
$$
For every $S\subseteq I$ at this same centre, [subset_error](CylinderRankUniform.lean) gives
$$
0\le\sum_{p\le\lceil e^V\rceil}h_S(p)\bigl(s_p-F_{p,W}(a)\bigr)<1.
$$
The error bound follows by summing $h_S(p)/(1+H)$, whose total is at most $H/(1+H)$. The cost is one unit for the entire window.

For odd $p$, [odd_coeff](CylinderRankAlternating.lean) proves that the odd polynomial coefficients are nonnegative and the even ones are nonpositive. Taking absolute values within each group produces two [nonnegative sums](CylinderRankChannels.lean) $O_S,E_S$ with $\sum_p h_S(p) F_{p,W}(a)=O_S-E_S$. The parity here refers to the **polynomial index** $k$. The derivative orders $m_k$ are all odd.

## One signed reading and one upper estimate

For cell $m$ let $\widehat B_m=\sum_{m/2<p\le m}F_{p,W}(a)\log p$ and $C_m=m-\lfloor m/2\rfloor$. Choose
$$
S_*=\{m\in I:\widehat B_m\le C_m\}.
$$
This choice uses the moments alone, without knowing which primes split. Write $R_S=\sum_{m\in S}w_m C_m$ using the clipped weights in the historical definition. Then [active_channels](CylinderRankEnclosure.lean) gives
$$
M=\sum_{m\in I}w_m(C_m-\widehat B_m)_+=R_{S_*}+E_{S_*}-O_{S_*}.
$$
Let $A$ denote the original green-rank area. Let $J$ be the signed reading of the actual arithmetic cylinder on $S_*$, with no positive part inside this sum. For a Galois field and $U\ge\max(4,2|\operatorname{disc} L|)$ the following bounds hold unconditionally.
$$
 J\le A\le M<J+1 .
$$
Here [reading_le, reading_lower](CylinderRankOnePrice.lean) give the outer comparisons and [area_enclosure](CylinderRankEnclosure.lean) gives the middle one. The threshold is a sufficient way to omit the finitely many ramified primes, so the degree-one count on the contributing primes agrees with the complete-splitting weight. The interval has length less than one even if $S_*$ includes a cell with a negative actual score.

For the same $X_m,Y_m,D$ as in [the earlier cylinder calculation](Windows.md), [reading_oriented](CylinderRankOnePrice.lean) is the identity
$$
18J=\sum_{m\in S_*}w_m\langle DX_m,DY_m\rangle .
$$
The signed reading $J$ is also the fresh coefficient of the square-zero carry form and equals the second input minus the first input of [two_caps](../../early/LiuOpeningCarry.lean). [cofinal_iff_one_price](CylinderRankOnePrice.lean) shows that the full family of price bounds on this one set suffices. Equivalently, [cofinal_iff_active](CylinderRankEnclosure.lean) leaves the following **single comparison** per chosen window.
$$
 R_{S_*}+E_{S_*}\le e^{\kappa U}+O_{S_*}.
$$
For each field in [AllWindows](CylinderRankSelector.lean) and every $0<\kappa<1/2$ one must choose $\delta>0$ before the starting threshold. After every $U_0$ choose $U\ge\max(0,U_0)$ and $V=(1+\delta)U$. Any fixed positive stride works for the reduction. [unit_absorbed](CylinderRankTwoSums.lean) absorbs the unit by using $\kappa/2$ on the input side and going far enough.

The bounds measure the approximation error. They leave the size of $M$ open. All formulas use exact real arithmetic. The interpolation degree grows with the window endpoint, and no finite precision or efficiency estimate is claimed.
