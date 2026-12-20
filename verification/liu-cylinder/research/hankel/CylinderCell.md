# From signed cells to smooth prime increments

This is a **conditional estimate with a written proof**. It uses a prime number theorem with no error rate and a bound on overlapping fitted losses. It makes no assumption on zero locations. The bound on the fitted losses is still an arithmetic hypothesis. The [longer-block criterion](CylinderPair.md) uses another argument and different quantifiers.

## One fixed width

Fix $0<\beta\le 1/10$, $r=e^{-\beta}$, weights $0\le a(p)\le1$ and assume

$$
\sum_{p\le x}a(p)\log p=\lambda x+o(x).
$$

This is available for Frobenius class weights by Chebotarev. The identity of the splitting field of $x^3-x-1$ takes completely split primes, omits a fixed finite initial segment, and has $\lambda=1/6$. With $c=\lambda\beta(1-r)$ put

$$
T_r(z)=\max(0,\min(z-r,1-rz)),\quad U(X)=\sum_p a(p)\log p\, T_r(X/p),\quad
f(t)=e^{-t/2}(U(e^t)-ce^t).
$$

In the notation of B. Liu, *On a complete written proof of the Extended Riemann Hypothesis for Dedekind zeta functions*, Hexagon 2612.04369v1, Input 1.1 and Lemma 115.A, set

$$
F(y)=\begin{cases}3y-4y^2/3+y^3/4,&0<y\le1,\\
4-(\log y+25/12)/y,&y\ge1,\end{cases}
\qquad Z(X)=\sum_p\frac{a(p)\log p}{p}F(X/p).
$$

Since $F(y)=O(y)$ near zero, this sum converges. Take $t_m=s\log m$, $I_m=[t_m,t_{m+1}]$, $\delta_m=t_{m+1}-t_m$. Choose one of the following sampling rules.

* For $0<s\le4$ use the two point readings $x_m=m^{s/2},\ y_m=U(m^s)/x_m$.
* For $0<s\le6$ use the signed means

$$
x_m=\frac{2((m+1)^{s/2}-m^{s/2})}{\delta_m},\qquad
y_m=\frac1{\delta_m}\int_{I_m}e^{-t/2}U(e^t)\,dt .
$$

**Written theorem.** Suppose for all sufficiently large integers $j$, with $M=2^j$ and fixed $C,N\ge0$,

$$
V_j=\min_b\sum_{M\le m<4M}\frac{(y_m-bx_m)^2}{m}\le C(1+j)^{2N}.
$$

Then, uniformly for $X\ge1,\ q\ge1$,

$$
|Z(qX)-Z(X)-4\lambda\log q|\ll(1+\log X)^N/\sqrt X .
$$

For the upper bound in Liu's finite sum (2) take $X=m^2$, truncate at $(qX)^2$, then replace the upper dilation $q$ by $q(1-6/m)$ for admissible large $m,q$. Each term removed is nonnegative and $F$ is increasing. Restoring any fixed omitted primes costs $O((1+\log X)/X)$ by the upper piece of $F$. At fixed cutoff and allowance the left endpoint works for every class for which an admissible dilation works. See [the endpoint lemma](LiuEndpoint.lean). A result about the identity alone is specific to that class. The full input requires all classes.

## Computing an entire cell

For $a,b\ge0$ put $G_{a,b}(t)=2e^{-t/2}(a e^{t/2}-b)_+^2$. Its derivative, also at the bend, is $e^{-t/2}(a^2e^t-b^2)_+$. A primitive of $e^{-t/2}T_r(e^t/p)$ is

$$
G_{\sqrt{r/p},1}-(1+r)G_{1/\sqrt p,1}+G_{1/\sqrt p,\sqrt r}.
$$

This follows from the three-ramp identity in [the split test](CylinderPair.md). Evaluate at both endpoints, subtract, multiply by $a(p)\log p$ and sum over the finitely many tents meeting the cell. A whole tent contributes $4(1-\sqrt r)^2/\sqrt p$ before the weight. At $r=15/16$ the prime $101$ is split, with ordered cubic roots $93,89,20$. Its tent is invisible at $2^6$ and $3^6$, yet contributes $4(1-\sqrt r)^2\log(101)/\sqrt{101}\simeq0.00185218$ between them. Lean checks the [primitive](TentCell.lean), [full tent and finite sum](TentCellRow.lean).

## Two identities for the proof

Use the density

$$
\kappa(u)=\begin{cases}6-8u+3u^2,&0<u\le1,\\ u^{-2},&u>1.\end{cases}
$$

It is positive. Below one its mass and first moment up to $y$ are $6y-4y^2+y^3$ and $3y^2-8y^3/3+3y^4/4$. Above one they are $4-1/y$ and $\log y+13/12$. Hence the total mass is four and $F(y)=\int_0^\infty\kappa(u)(1-u/y)_+du$. Combining three ramps at $y/r,y,ry$ gives

$$
F(y/r)-(1+r)F(y)+rF(ry)=\int_0^\infty\kappa(u)T_r(u/y)\,du.
$$

Apply this at $y=X/p$. Use $T_r(z)=zT_r(1/z)$ and monotone convergence on the nonnegative integral, then center. For

$$
D_H(t)=e^{t/2}(Z(e^{t+H})-Z(e^t)-4\lambda H),\qquad
\Phi(v)=e^{3v/2}\kappa(e^v)
$$

we obtain, on putting $u=e^v$,

$$
D_\beta(t)-e^{-\beta/2}D_\beta(t-\beta)
=(\Phi*f)(t)=\int_{\mathbb R}\Phi(t-w)f(w)\,dw.
$$

The centering subtracts $4c e^{t/2}$ on both sides. Independently, expanding four values of $Z$ gives

$$
D_H(t)-e^{-\beta/2}D_H(t+\beta)=D_\beta(t)-e^{-H/2}D_\beta(t+H).
$$

See [ramps](LiuRamp.lean), [integrals](LiuMixture.lean), [positivity](LiuPositive.lean), [finite row](LiuIntegralRow.lean) and [commuting increments](LiuCommuting.lean).

## Recovering the center

One has $x_m\asymp m^{s/2}$ under either rule. Both $\sum x_m^2/m$ over the block and the mass on its intersection with the next block are comparable to $M^s$. If $b_j$ is the minimizer, the triangle inequality on the shared indices gives

$$
|b_j-b_{j+1}|\ll 2^{-js/2}(1+j)^N .
$$

Rescale $p/X$ on $[r,1/r]$ in the assumed prime number theorem. Integration of the two pieces gives $U(X)/X\to\lambda\int_0^\infty T_r(1/v)dv=\lambda\beta(1-r)=c$. The ratios $y_m/x_m$ converge to the same center, also for means because they are weighted averages of that ratio. Each $b_j$ is a positive weighted average of the ratios. Summing to its known limit gives $|b_j-c|\ll2^{-js/2}(1+j)^N$. The [completed square](QuaternionFit.lean) yields

$$
\sum_{M\le m<4M}(y_m-cx_m)^2/m\ll(1+j)^{2N}.
$$

See [the drift estimate](QuaternionDrift.lean) for the formal implication given an envelope and convergence. Isolated good blocks need not provide this overlap.

## The power saved by retaining the signed mean

On $[t_M,t_{2M+1}]$ take a one-sided representative of $f'$. Its total variation is $O(M^{s/2})$. Each contributing tent has at most three corners. Its derivative jumps and the integral of the absolute second derivative off the corners cost $O_{r,s}(M^{-s/2}\log p)$. Sum over $p\le(2M+1)^s/r$ by Chebyshev and include the smooth centering.

For point samples the integral of the absolute linear interpolation error on a cell is at most $\delta_m^2\operatorname{Var}_{I_m}(f')$. The interpolating slope is the average derivative. Both $\Phi(v)$ and $\Phi'(v)$ are $O(e^{-|v|/2})$ by the two pieces above. Weighting by $\Phi(t-w)$ costs $O_s(e^{-|t-t_M|/2})$ across this block.

For cell samples, use on each $I_m$ the line $L_m$ through the two consecutive signed means $y_m-cx_m,y_{m+1}-cx_{m+1}$ at their respective midpoints. Each line integrates exactly on both cells since its mean is its midpoint value. Also

$$
\sup_{I_m}|f-L_m|\ll\delta_m\operatorname{Var}_{I_m\cup I_{m+1}}(f').
$$

To see this subtract an affine function agreeing with $f$ at the left endpoint and having a one-sided derivative there as slope. The interpolation reproduces affine functions. The remaining function and its two means are bounded by the combined length times the variation. The interpolating line on the first cell is bounded by three times that quantity, since the two midpoints are half the combined length apart.

In the weighted integral subtract $\Phi(t-t_m)$ from $\Phi(t-w)$. The zero mean of $f-L_m$ permits this exactly. The derivative bound supplies a third factor of $\delta_m$. See [adjacent means, cancellation and cubic error](TentAverage.lean) for the precise local hypotheses. Each variation enters at most twice.

In both cases the integrals of the lines cost $O((1+j)^N)$ before the exponential factor, by Cauchy–Schwarz, $\delta_m\le s/m$ and the estimate at the recovered center. Thus for $k=2$ with points and $k=3$ with means,

$$
\left|\int_{t_M}^{t_{2M}}\Phi(t-w)f(w)\,dw\right|
\ll_s e^{-|t-t_M|/2}\left((1+j)^N+M^{s/2-k}\right).
$$

The second term in parentheses is bounded for $s\le2k$. Sum over the arithmetic progression $t_M=js\log2$. On the omitted left half-line $f$ is bounded. Hence $|(\Phi*f)(t)|\ll (1+t_+)^N$ for all $t$.

## All dilations from the same width

Iterate the first identity toward $-\infty$. Its terminal term vanishes since $Z(X)=O(X)$ for $X\downarrow0$. Thus $|D_\beta(t)|\ll (1+t_+)^N$. For each fixed $H>0$ the prime number theorem gives $e^{-t/2}D_H(t)\to0$ as $t\to\infty$. Indeed, on compact ratio intervals rescale as above and use

$$
\lambda\int_0^\infty (F(e^Hy)-F(y))\,dy/y=4\lambda H.
$$

For this equality integrate $e^u yF'(e^u y)$ over $0\le u\le H$ first, then use $F(\infty)-F(0)=4$. For the tails, $yF'(y)\ll y$ below one and $yF'(y)\ll(1+\log y)/y$ above. Chebyshev on dyadic shells gives summable bounds $O_H((1+n)2^{-n})$, uniformly in the initial scale.

Now iterate the second identity toward $+\infty$. For each fixed $H$ the terminal term just proved tends to zero. The surviving estimate

$$
|D_H(t)|\ll\sum_{k\ge0} e^{-k\beta/2}
\left((1+(t+k\beta)_+)^N+e^{-H/2}(1+(t+k\beta+H)_+)^N\right)
\ll(1+t_+)^N
$$

has a constant independent of $H$. Set $H=\log q$ and divide by $\sqrt X$. At $q=1$ the increment is zero.
