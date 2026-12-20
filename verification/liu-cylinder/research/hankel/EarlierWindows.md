# Recovering signed area from earlier windows

*Nick Scott · Research note · 20 December 2026*

At scale $64$, the split prime $59$ contributes nothing to the current narrow tent. Two earlier windows recover its entire contribution to the cumulative reading. The same calculation works for every prime at once. It also explains why the orientation of a full quaternion turn tells us something about Liu's example.

The finite identities below use no distribution estimate. The final sign criterion is a written equivalence. The direct arithmetic proof of the eventual sign remains open.

## The first difference and the boundary

Use the notation of [the two-interval calculation](CylinderPair.md). Let $X=e^t$, $r=e^{-\beta}$, $q=\sqrt r$, $\beta>0$, and take the completely split primes $p>K$ of the splitting field of $x^3-x-1$, with $K\ge23$. All sums in this section use just these primes. Set

$$
\begin{aligned}
T_r(z)&=\max(0,\min(z-r,1-rz)),\\
A_\beta(t)&=X^{-1/2}\left(\sum_p\log p\,T_r(X/p)
                       -\frac{\beta(1-r)X}{6}\right),\\
H_K(X)&=\sum_p\log p\,(1/p-1/X)_+,\\
G_\beta(t)&=\sqrt X\left(H_K(X/r)-H_K(X)-\beta/6\right).
\end{aligned}
$$

Writing $\theta_K(y)=\sum_{p\le y}\log p$ gives the signed area

$$
G_\beta(t)=\sqrt X\int_X^{X/r}\frac{\theta_K(y)-y/6}{y^2}\,dy.
$$

Put $h_r(z)=(z-r)_+-(z-1)_+$. Its graph rises from zero at $r$ to $1-r$ at $1$, then stays constant. Direct subtraction gives

$$
 T_r(z)=h_r(z)-h_r(rz),\qquad
 X(H_K(X/r)-H_K(X))=\sum_p\log p\,h_r(X/p).
$$

Thus $A_\beta(t)=G_\beta(t)-qG_\beta(t-\beta)$. Iterating $N$ times gives

$$
G_\beta(t)=\sum_{j=0}^{N-1}q^j A_\beta(t-j\beta)+q^NG_\beta(t-N\beta).
$$

If $Xr^{N-1}\le K$, both terminal prime sums vanish. The correction is exactly $-\beta\sqrt X r^N/6$. An upper bound $B$ on just the displayed samples gives

$$
 G_\beta(t)\le B\frac{1-q^N}{1-q}-\frac{\beta\sqrt X\,r^N}{6}.
$$

The geometric factor is the exact maximum error amplification for arbitrary perturbed samples, as equal errors show. This extremal statement concerns perturbations of a vector of readings. It makes no assertion that primes attain equality.

At $K=23$, $X=64$ and $r=15/16$ the only contributing split prime for the cap is $59=5^2+5\cdot2+6\cdot2^2$. After removing the common factor $\log(59)/8$ its weights are

| Tent center | Prime weight |
|---|---|
| $64$ | $0$ |
| $60$ | $11/236$ |
| $225/4$ | $15/944$ |
| Earlier | $0$ |

The two contributions add to $1/16$. The exact stop at $N=17$ gives $G_\beta(\log64)=\log(59)/128-(4/3)\log(16/15)$.

## Keeping only the recent past

Apply the recurrence to $G_\beta(t-\beta)$ and stop at $J=\lceil t/(2\beta)\rceil$. The retained centers $Xr^j$, $1\le j\le J$, are comparable at the lower end to $\sqrt X$ and at most $rX$. Every contributing prime is strictly below $X$. Chebyshev gives $G_\beta(u)=O(\beta e^{u/2})$, so the lost boundary is $O(\beta)$, uniformly for $t>0$. For fixed width the ordinary prime ideal theorem gives $\theta_K(y)-y/6=o(y)$ and hence the boundary is $o(1)$.

For $t=s\log m$ with fixed $s>0$, round to $n_j=\lfloor m r^{j/s}\rfloor$. The grid reading

$$
 \widetilde G_m=\sum_{j=1}^J q^{j-1}A_\beta(s\log n_j)
$$

uses only earlier integers. To check the rate, write $z_\rho=\rho-1/2$ and $\alpha=\sup_\rho\Re z_\rho$ for the field zeros. In the [prime-only expansion](CylinderPair.md) the constant from removing squares is $-D(0)/3$, with

$$
 D(z)=\frac{(1-e^{-\beta(1/2-z)})(1-e^{-\beta(1/2+z)})}{1/4-z^2}.
$$

In the expansion for $G_\beta$ replace $D(z)$ by $D(z)/(1-qe^{-\beta z})$. To see this use $N=1+\lfloor t/\beta\rfloor$. The spectral endpoint is $O(q^N)$ by absolute convergence at the bounded argument $t-N\beta$. Geometric domination handles the $o(1)$ errors. The new multiplier is nonzero for $0<\Re z<1/2$. The argument for both signs in [short windows](../prime-lists/ShortWindows.md) therefore applies. The finite half moment of the original coefficients bounds the rounding error by

$$
 o(1)+O_{s,\beta}\left(\sum_{j=1}^J q^{j-1}(mr^{j/s})^{s\alpha-1/2}\right)
 = o(1)+O_{s,\beta}(m^{s\alpha-1/4}).
$$

Indeed $mr^{j/s}\gg_{s,\beta}\sqrt m$ throughout. Thus for either sign the maximum of $(\pm\widetilde G_m)_+$ over $M\le m\le\lfloor M(\log M)^{4/s}\rfloor$, after adding one, has logarithm $(\alpha+o(1))s\log M$. This step uses the zero expansion to identify the rate. The exact finite recovery above needs none of it.

## One full turn from 41 translates

The [existing stencil](TurnStack.lean) has a useful factorization. For arbitrary $a$ set $E(t)=\sqrt X(H_K(X)-t/6-a)$. Then

$$
 G_\beta(t)=qE(t+\beta)-E(t),\qquad
 A_\beta(t)=q(E(t+\beta)+E(t-\beta))-(1+q^2)E(t).
$$

The homogeneous recurrence has coefficients $b=(1+r)/q$ and $-1$, giving the ratio $1/b^2=r/(1+r)^2$. At $r=15/16$ this is $240/961$, below $1/4$ by $1/3844$. [Grama's exercise 1.2](https://kgrama.github.io/sbp-grh/papers/cards/ns-erh-workbook.html#ex-1.2) treats the repeated-root boundary. The same second-order form suggested looking for the two first differences here. The arithmetic input and the orientation above are particular to this tent.

For any positive integer $h$, subdivision gives $G_{h\beta}(t)=\sum_{i<h}q^iG_\beta(t+i\beta)$. Subtract the delayed copy at width $h\beta$ and telescope to obtain

$$
 A_{h\beta}(t)=\sum_{0\le i,j<h}q^{i+j} A_\beta(t+(i-j)\beta)
 =\sum_{|k|<h}q^{|k|}\frac{1-r^{h-|k|}}{1-r}\,A_\beta(t+k\beta).
$$

Dividing by $(1-q^h)^2$ gives a convex average of the narrow readings divided by $(1-q)^2$. At $\beta=(\log 2)/7$, seven steps double the scale and 21 give a factor of eight. The 441 pairs in the second case collapse to 41 positive weights.

For $Y=kX/8$ take $f(k)=Y(H_K(Y)-\log(Y)/6-a)$ at $k=1,8,64$. The [second quaternion coefficient](TurnPaint.lean) has $i$ component

$$
 -56\left(\frac98 f(8)-f(1)-\frac18 f(64)\right)
   =56\sqrt X\,A_{\log 8}(t).
$$

This sign uses the forward vertex order. Reversing the loop reverses the sign. Substitute $t-\log 8$ for $t$ throughout and the 41 centers run from $t-41\beta$ to $t-\beta$ in log coordinates. The last upper endpoint is $X$ and has zero weight.

## From a sign to Liu's question

For $b=\log4$ or $\log8$, put $R=e^{-b}$ and let $D_b$ denote the same transform at width $b$. On the line the terms $D_b(i\gamma)$ are nonnegative. The completed explicit formula used for the triangular window gives

$$
\begin{aligned}
 S_b&=\sum_\gamma D_b(i\gamma)\\
 &=(2b+3\log23-6\log(2\pi)-6\gamma_{\rm E})(1-R)
       +6\{bR-(1-R)\log(1-R)\},\\
 6\limsup_{t\to\infty} A_b(t)&\le S_b-8(1-\sqrt R)^2 .
\end{aligned}
$$

The smallest norm contributing to the field logarithmic derivative is eight, and the endpoint weight is zero. The prime-square correction is the negative term in the second line of estimates. In particular the limsup is below $-0.059$ at factor four and below $-0.315$ at factor eight. Off the line the growing modes have nonzero coefficients, so both signs occur on every sufficiently late block by [the two-interval proof](CylinderPair.md). Thus eventual negativity of the oriented quaternion reading alone is equivalent to the field line condition.

The wide arithmetic widths are outside the allowed narrow range of Liu's test. One can realize the comparison within that range. Use two groups of 14 or 21 intervals, each of width $\beta=(\log2)/7$. Take the identity throughout, starts $j(\beta+e^{-2t})$ and $t+j(\beta+e^{-2t})$, and heights $1$ and $e^{t/2}$ respectively. Gaps are strictly positive. Closing them changes the signed correlation by $O(e^{-3t/2})$ since endpoints change by $O(e^{-2t})$, the cross integrand is $O(e^{-t/2})$ and the relevant prime-power mass is $O(e^t)$. The mean term has the same bound on its change. In this version all powers remain. Writing $b=14\beta$ or $21\beta$ gives

$$
 6 Q(t)=-\sum_\rho D_b(z_\rho)e^{z_\rho t}-2b(1-e^{-b})+o(1).
$$

The computed $S_b$ is smaller than $2b(1-e^{-b})$ in both cases. The same sign criterion follows for these actual lists. For a fixed-gap construction the next section uses twelve intervals per copy.

The comparison with [Liu, Theorem 12.2](https://hexagonmath.org/2612.02665v2) uses the $S_3$ holomorphy argument in [the two-interval note](CylinderPair.md). The sign is measured before taking the positive part. No value of the optimal constant at a finite horizon is inferred.

## One loop for all prime powers

The area above uses first powers. Here is a way to keep the entire signed numerator, including the contribution of a transposition when it is squared. Use $K\ge23$, $u=41/39$, $R=221/200$, $r=1/R$, $q=\sqrt r$, $b=\log R$, $d=2\log u$ and $t=\log X>11d+b$. Both rows have starts spaced by $d$ and width $b<1/10$. The gap $d-b$ is positive. Give positions $id$ and $t+id$ the heights $v_i u^i$ and $\sqrt X v_i u^i$, respectively, for $i=0,\ldots,11$. Take the identity label throughout.

Put $w_k=\sum_i v_i v_{i+k}$ with zero extension, $P=\sum_k w_k u^{-k}$ and $c=b(1-r)/6$. At an unramified prime $p$, the order of Frobenius is one, two or three when the cubic has three, one or zero roots, respectively. With $g_p$ a Frobenius representative set

$
\begin{aligned}
 S(Y)&=\sum_{p>K,\ell\ge1,\ g_p^\ell=e}\log p\,(Y/p^\ell-1)_+,\\
 \Phi(Y)&=\sum_{k=-11}^{11}w_k u^{-k}S(Yu^{2k})
       -\frac P6(Y-1)\log Y +\frac{2cP}{(1-q)^2}\sqrt Y.
\end{aligned}
$

Use $(1,\Phi(X/R)),(R,\Phi(X)),(R^2,\Phi(RX))$ in that order. Write $G$ for the signed area after closing the loop. The exact signed numerator in [Liu's normalization](https://hexagonmath.org/pdf/2612.02665v2#page=7) is

$
 Q=\frac{2G}{R(R-1)\sqrt X}.
$

Indeed, at $N=p^\ell$, the only possible overlap takes interval $i$ in the first row to interval $j$ in the second since $Ru^{22}<8<K$. With $k=j-i$ its coefficient before $\log p$ is

$
 \sqrt X v_i v_j u^{i+j}
 \left(\frac1{\max(Nu^{2i},Xu^{2j})}-\frac r{\min(Nu^{2i},Xu^{2j})}\right)_+
 =\frac{v_i v_j u^{-k}}{\sqrt X}T_r(Xu^{2k}/N).
$

The centering term is $cP(2+\sqrt X+1/\sqrt X)$. The determinant gives $2G=R(R-1)\Delta\Phi$ for $\Delta f=r f(RX)-(1+r)f(X)+f(X/R)$. Apply this operator to the three functions in the profile. It sends the hinge to $T_r(X/N)$, $(Y-1)\log Y$ to $b(1-r)(X+1)$ and $\sqrt Y$ to $-(1-q)^2\sqrt X$. These are the required coefficients.

For example $37$ has just one cubic root, $13$. Choose $K=23$ and $X=37^2$. The first power contributes zero and the second contributes $w_0(1-r)\log(37)/37$. Only $k=0$ can contribute here because $d>b$.

[TurnCorrelation](TurnCorrelation.lean) proves the three finite transformations, the area identity and the quaternion coefficient for arbitrary finite weighted hinges. Take $h=\sqrt X$, $L=\log X$, $z_i=u^{2k}/p^\ell$ and coefficient $w_k u^{-k}\log p$ for each pair $(k,p^\ell)$, cutting at $p^\ell<8X$. The overlap argument above identifies the arithmetic input to that theorem. The [exact check](check_planimeter.py) separately compares all $24^2$ overlaps against the triangle for the unit row and the row $(5,7,8,8,9,9,9,9,8,8,7,5)$. It checks the mean in the quadratic field and the contribution at $37^2$ explicitly.

## Reproduction

[The tent check](check_tent_correction.py) compares the cubic and the principal form, verifies the boundary at every step for the listed examples and works exactly with $2r^7=1$ in the change of width. [The second check](check_packet.py) encloses the sign margins by rational arithmetic and compares 24 actual intervals with the translated tents at twelve scales. All three checks use Python 3.11 or later and the standard library. [TurnResolvent](TurnResolvent.lean) and [TurnWidth](TurnWidth.lean) give the finite recurrences. The analytic statements above are written proofs.
