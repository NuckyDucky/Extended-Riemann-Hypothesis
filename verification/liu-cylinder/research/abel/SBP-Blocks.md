# Detecting a field zero with one signed sum over a block

My [square test](SBP-Field.md) used a separate bound at every square. I can allow the readings to cancel one another. There is a second saving. The starting index of the block can itself be a square.

Let $K$ be a number field, $d=[K:\mathbb Q]$ and $\Lambda_K(p)=\log p\sum_{\mathfrak p\mid p,\ f_{\mathfrak p}=1}1$. I retain the ramified primes. For $p\le X$ use the weight

$$
w_X(p)=\max\left(0,\min\left(\frac1p-\frac1X,\frac2X-\frac1{2p}\right)\right).
$$

Write

$$
u(k)=\sum_{k^2/4<p\le k^2}\Lambda_K(p)w_{k^2}(p)-\frac{\log2}{2},
\qquad B(m)=\sum_{m\le k<2m}u(k).
$$

**[Theorem](AbelSignedBlocks.lean#L541-L559).** For a Dedekind continuation $Z$ of $K$, suppose $Z(\rho)=0$ and
$(1+a)/2<\Re\rho<1$ for some $a>0$. For every $C\ge0$ there are arbitrarily large integers $j$ with

$$
|B(j^2)|> C(j^2)^a.
$$

Consequently, a bound $|B(j^2)|=O_{K,a}((j^2)^a)$ for every $a>0$ implies the field Riemann hypothesis by reflection. This is the remaining arithmetic estimate. I have not proved it. The [absolute sum bound](AbelSignedBlocks.lean#L383-L412) $\sum_{m\le k<2m}|u(k)|=O_{K,a}(m^a)$ for every $a>0$ also suffices by the triangle inequality. In the signed theorem the absolute value is taken only **after** summing.

The block itself is one finite prime sum. Extend $w_X(p)$ by zero when $p>X$ and put $V_m(p)=\sum_{m\le k<2m}w_{k^2}(p)$. The [reordered sum](AbelSignedBlocks.lean#L562-L589) through $4m^2$ reduces, since the lower weights vanish, to

$$
B(m)=\sum_{m^2/4<p\le 4m^2}\Lambda_K(p)V_m(p)-m\frac{\log2}{2},\qquad V_m(p)\ge0.
$$

For the [sextic and quadratic fields](SBP-Windows.md) the difference of the two block sums therefore isolates $2\chi_{\rm std}$ once the interval has left $23$. Grouping the windows allows compensation among different cutoffs. It leaves the size of the resulting signed sum open.

## The integral that retains the signs

Use the full shell $J$ from [the Mellin calculation](AbelShell.lean#L19-L70), built from the three dilations of the Abel remainder extended by zero below $1$. For $X>4$ it is the same sum as the prime reading with all prime powers restored. Put

$$
D(v)=\int_0^v J(t^2)\,dt,\qquad z=1-2s,\qquad
M(s)=(1-2^{1-s})(1-2^{-s}).
$$

For $\Re s>3$, substituting $X=t^2$ and then interchanging integrals gives

$$
\int_0^\infty J(X)X^{-s}\,dX
=2\int_0^\infty J(t^2)t^z\,dt
=-2z\int_0^\infty D(v)v^{z-1}\,dv.
$$

[I justified the interchange by absolute integrability](AbelSignedBlocks.lean#L33-L114). Integrating $v^{\Re z-1}$ over $v>t$ gives $t^{\Re z}/(-\Re z)$, so the absolute double integral is finite by the original convergence on this half-plane.

If $D(v)=O(v^a)$, the last transform is holomorphic for $\Re s>(1+a)/2$. The lower endpoint causes no problem since $D(v)$ vanishes for $0<v<1$. Substituting the identity in the equation for $F(s)=(s-1)Z(s)$ gives

$$
M(s)F'(s)=-\left[-2s(s-1)z\int_0^\infty D(v)v^{z-1}\,dv+M(s)\right]F(s).
$$

[The equation continues to the same half-plane](AbelSignedBlocks.lean#L133-L180). Since $M(\rho)\ne0$ inside the strip, a local integrating factor would propagate a zero to a disk. This contradicts $F(4)\ne0$.

## From the signed sum to the integral

Set $L=2d(\log 4+4)$ and choose $C_\psi\ge0$ with $\psi(X)-\vartheta(X)\le C_\psi\sqrt X$. The [prime-power correction](AbelPrimeShell.lean#L36-L65) and [change of the prime sum](AbelSquareMesh.lean#L72-L108) give, for $k\ge3$ and $k\le t\le k+1$,

$$
|J(t^2)-u(k)|\le 2d C_\psi/t+L(t^2-k^2)/k^2
\le (2d C_\psi+3L)/k.
$$

[The cost](AbelSignedBlocks.lean#L245-L301) over $m\le k<2m$ is at most $2d C_\psi+3L$. Thus $D(2m)-D(m)=B(m)+O_K(1)$. Also $|J(t^2)|\le L+(\log2)/2$ for $t\ge3$ by Chebyshev, so an extra unit interval costs $O_K(1)$.

Suppose first that $B(m)=O(m^a)$ for all sufficiently large integers $m$. [Halve an integer](AbelSignedBlocks.lean#L305-L372) $n$ repeatedly, rounding down each time. The successive differences of $D$ cost a geometric sum of order $n^a$ because $a>0$. The bounded unit interval cost extends the estimate to real $v$. This proves the required growth of $D$.

## Why the starting squares suffice

[The forward difference](AbelSignedBlocks.lean#L416-L458) $b(m)=B(m+1)-B(m)$ is $u(2m)+u(2m+1)-u(m)$. For $m\le x\le y\le4x$ the prime estimate gives $|u(y)-u(x)|\le5L(y-x)/m$. Consequently $|b(n)-b(m)|\le25L(n-m)/m$ for $m\le n\le4m$.

For $m=j^2\le n\le r=(j+1)^2$, with $j\ge1$, summing the last inequality costs at most $25L(3j)^2/j^2=225L$. Hence both $B(n)$ and $B(r)$ lie within $225L$ of the same affine function $B(m)+(x-m)b(m)$ at their respective arguments. [Eliminating the slope](AbelSignedBlocks.lean#L460-L515) gives

$$
|B(n)|\le 2|B(m)|+|B(r)|+450L.
$$

Since $r\le4n$, the estimate at square starting indices supplies the estimate at every starting index. The argument requires all sufficiently large $j$ for each $a$.

## Verification

[Lean source](AbelSignedBlocks.lean). I used Lean 4.37.0 and the pinned Mathlib and field dependencies from the [independent route](SBP-Audit.md). The analytic proof, the comparison with the discrete sums, the interpolation and the final implications are checked in Lean. The printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`.
