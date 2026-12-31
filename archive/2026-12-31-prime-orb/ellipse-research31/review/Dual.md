# A square-root modulus bound for periodic squarefree ideal sums

Written proof, 31 December 2026. It uses only the arithmetic table for discriminant −23, finite Fourier orthogonality, a smoothed lattice count proved below, and an upper bound for the harmonic mass of the absolute inverse, with an independent derivation at the end. No zero-free region or prime equidistribution is used. All arithmetic function inputs are on positive integers.

Write $Q_0=x^2+xy+6y^2$, $Q_1=2x^2+xy+3y^2$, $a=(A-B)/2$, $m=(A+2B)/2$ where $A,B$ are their full representation counts. Let $b*a=1_*$, $u=|b|$, and $q(n)=\sum_{d^2\mid n} b(d)a(n/d^2)$. Assume the multiplicative prime-power table in [Review §2](../../digest31-review/Review.md). In particular $|q|=u$ by dividing $b_p(T^2)$ by $b_p(T)$ in the four cases. Write $\mathcal L(x)=\log(2x)$ for $x\ge1$ and $D_c=\sum_{r\mid c}1/r$.

**Theorem.** Uniformly for $X\ge1$, $c$ a positive integer and $h$ a complex $c$-periodic function with $|h|\le1$,
\[
 \left|\sum_{n\le X} q(n)h(n)\right|
 \ll \frac{\min\{X,\sqrt{cX}\,\mathcal L(c)\sqrt{D_c}\}}{\mathcal L(X)^{1/3}} .
 \tag{1}
\]
In particular one may use $c^{1/2+\epsilon}\sqrt X/\mathcal L(X)^{1/3}$ for any fixed $\epsilon>0$, or $c\sqrt X/\mathcal L(X)^{1/3}$ with an absolute implied constant. This is a bound for a sharp cutoff. Its gain over the explicit finite estimate in Review concerns order of growth. The implicit constant has not been optimized.

**A useful intermediate bound.** For $L\ge1$ put $S(L)=\sum_{n\le L^2}a(n)h(n)$. Then
\[
 |S(L)|\ll
 \begin{cases}
 L^2 & L\le \sqrt c,\\
 \sqrt c L \sqrt{D_c}&\sqrt c\le L\le c,\\
 c\sqrt L+c^{2/3} L^{2/3} & L\ge c.
 \end{cases}
 \tag{2}
\]
For $L\ge c$ the last bound is $\ll\sqrt c L(c/L)^{1/3}$ by direct comparison.

## Proof of (2)

The first estimate follows by counting lattice points in a square of side $O(L)$. In the remaining cases write $Q=Q_i$, $H=\operatorname{Hess} Q$, $Q^*(x)=x^{\mathsf T}\operatorname{adj}(H)x/2$. Then $\det H=23$ and $Q^*$ is integrally equivalent to $Q$ by a quarter turn. At **every** positive modulus $c$ the two forms have the same complete histogram, by [EllipseCRT30.residue_equiv](../../ellipse-crt30/EllipseCRT30.lean), or directly by using $(x-3y,x+y)/2$ away from 2 and $(3x-3y,x+2y)/3$ at 2. The common determinant also gives equal areas. Both origins cancel.

### Smoothing

Set $\delta=\frac14 (c^2/L)^{1/3}$, so $0<\delta\le L/4$. Fix a nonnegative smooth probability density supported in $\{Q^{1/2}\le 1\}$, dilate it to radius $\delta$ with integral 1, and let $G^\pm$ be its convolution with the indicator of the ellipse of radius $L\pm\delta$ in this norm. The indicator of the closed ellipse of radius $L$ lies between these two by the triangle inequality, inclusively. Use $G^+$ in both weighted counts and bound the error in each by the unweighted lattice sum of $G^+-G^-$. Neither the real nor imaginary part of the original weight must have a sign.

Use $\widehat G(\xi)=\int G(x)e(-x\cdot\xi)\,dx$, $e(t)=\exp(2\pi i t)$. For fixed $A>0$,
\[
 |\widehat G^\pm(\xi)|\ll_A L^2(1+L|\xi|)^{-3/2}(1+\delta|\xi|)^{-A}.
 \tag{3}
\]
The last factor follows by integrating by parts on the smooth density. The unit disk transform, after rotation, is $2\int_{-1}^1\sqrt{1-y^2}\ e(-|\xi|y)\,dy$. For $|\xi|>2$ split off endpoint intervals of length $|\xi|^{-1}$. They cost $O(|\xi|^{-3/2})$. Integrate twice by parts on the rest, using the bounds $O(|\xi|^{-1/2})$ for the endpoint amplitudes, $O(|\xi|^{1/2})$ for the endpoint derivatives and $O(|\xi|^{1/2})$ for the integral of the absolute second derivative. Scaling and the fixed linear maps to our two ellipses give (3).

For smooth compactly supported $G$, Fourier expansion of its $c\mathbb Z^2$-periodization yields the identity
\[
 \sum_{v\in\mathbb Z^2}h(Q(v))G(v)
 =c^{-2}\sum_{k\in\mathbb Z^2}\widehat G(k/c)
   \sum_{v\bmod c}h(Q(v))e(k\cdot v/c).
 \tag{4}
\]
Indeed the Fourier coefficients of the periodization are $c^{-2}\widehat G(k/c)$ by unfolding, the series converges absolutely by (3) for our $G$, and uniqueness follows by convolving with the product of Fejér kernels, an approximate identity on continuous periodic functions. For the unweighted comparison the modulus is 1. The zero term in the difference of the two smoothings is $O(L\delta)$ and (3) bounds the nonzero terms by $O(\sqrt L\,\delta^{-1/2})$ by geometric shells, also for $\delta>1$. This total error is $O(c^{2/3}L^{2/3})$. For the two weighted $G^+$ counts the zero terms cancel exactly by the histogram and area identities.

### Complete sums, including even and ramified moduli

Put $\widehat h(j)=c^{-1}\sum_{r\bmod c} h(r)e(-jr/c)$, so $\sum|\widehat h|^2\le1$. Group frequencies by $d=(j,c)$, $v=c/d$ (in this section $v$ denotes a positive integer), and $j=dt$ with $t\in(\mathbb Z/v)^\times$. Translation by $v$ along the coordinate axes kills the complete sum unless $k=d\lambda$. In that case the complete sum for this additive character is $d^2 G_v(t,\lambda)$ with
\[
 G_v(t,\lambda)=\sum_{x\bmod v}e_v(tQ(x)+\lambda\cdot x),\qquad e_v(y)=e(y/v).
\]
Take the unique term for $v=1$ in the trivial ring, including $j=0$.

Since $H$ has an entry 1 and determinant 23, elementary integral row and column operations reduce it to $\operatorname{diag}(1,23)$. Its kernel modulo $v$ has order $(v,23)$, always odd. For $z$ in this kernel $2Q(z)=0\bmod v$ and $(v,23)^2Q(z)=0\bmod v$ by homogeneity. Thus $Q(z)=0\bmod v$ without any division by 2. Translation by $z$ forces $\lambda$ to annihilate the kernel. This annihilator equals the image of $H$ since inclusion holds by symmetry and both groups have size $v^2/(v,23)$ by finite Fourier orthogonality. If $\lambda=Hy\bmod v$, then $s=Q(y)\bmod v$ is well defined and
\[
 G_v(t,\lambda)=G_v(t,0)e_v(-t^{-1}s),
 \qquad 23s= Q^*(\lambda)\bmod v.
\]
The first equality follows by completing the square with $t^{-1}y$. The second follows from the integral polynomial identity $Q^*(Hy)=23Q(y)$, valid also modulo even $v$. No inverse of 23 occurs. Squaring the absolute value and summing over differences $z$ leaves precisely the kernel terms, so $|G_v(t,0)|^2=v^2(v,23)$.

Define $A_d^2=\sum_{t\in(\mathbb Z/v)^\times}|\widehat h(dt)|^2$ and
\[
 R_v(s)=\sum_{t\in(\mathbb Z/v)^\times}
   \widehat h(dt)\frac{G_v(t,0)}v e_v(-t^{-1}s).
\]
Then $\sum_{d\mid c}A_d^2\le1$ and $\sum_{s\bmod v}|R_v(s)|^2\le23v A_d^2$, by orthogonality and injectivity of inversion. For this divisor, (4) at nonzero frequencies is exactly
\[
 \frac1v\sum_{\substack{\lambda\in\mathbb Z^2\setminus\{0\}\\\lambda\bmod v\in\operatorname{im}H}}
   \widehat G(\lambda/v) R_v(s(\lambda)).
\]

### Coupling the dual forms

Choose both initial smooth densities by pulling back the same radial density on the Euclidean disk along $H^{1/2}/\sqrt2$, with normalization to integral 1. By the linear change of variables, $\widehat G^+(\lambda/v)$ is the same function of the single integer $n=Q^*(\lambda)$ for the two forms. Indeed the dual radial variable is $2\sqrt{n/23}/v$, and the area multipliers are identical. Also $G_v(t,0)$ is identical by the complete histogram, hence so is $R_v$.

For $23\nmid v$ every $\lambda$ occurs and $s=23^{-1}n\bmod v$. For $23\mid v$, the preimage in $\mathbb Z^2$ of the image of $H\bmod v$ is exactly $\{\lambda:23\mid Q^*(\lambda)\}$. To see this, $H\bmod23$ has rank one and $Q^*\bmod23$ has rank one as a quadratic form, so its zeros are one line. This line contains the image of $H\bmod23$ by the polynomial identity. The divisibility condition in $\mathbb Z^2$ then has index 23, which is also the index of the preimage by the kernel calculation. For $\lambda=Hy+vz$,
\[
 n=23Q(y)+23v\,y\cdot z+v^2Q^*(z).
\]
Consequently $s=n/23\bmod v$ when $23\mid v$, even if higher powers of 23 divide $v$. Thus both the admissibility of a frequency and the index $s$ depend only on $n$. For each given $s$ the possible $n$ lie in one residue class modulo $v$, possibly even modulo $23v$.

The half-difference of the two dual sums is now a single sum over $n>0$ with coefficient **exactly $a(n)$**, by the quarter-turn equivalence. The following second moment saves a logarithm relative to bounding both rows separately:
\[
 \sum_{n\le Y}a(n)^2\ll Y.
 \tag{5}
\]
In fact the stronger local identity is
\[
 \sum_{j\ge0}a(p^j)^2T^j=
 \left(\sum_{j\ge0}(m*a)(p^j)T^j\right)
 \begin{cases}
 1-T^2 & p\ne23,\\
 1-T & p=23.
 \end{cases}
\]
The left factors are $(1+T)/(1-T)^3$ for principal, $(1+T)/(1-T^3)$ for turn, $1/(1-T^2)$ for inert, and $1/(1-T)$ for 23. Thus $m*a$ is a convolution of the pointwise square with the indicator of squares times arbitrary powers of 23, with the square part prime to 23. In particular $a(n)^2\le(m*a)(n)$. Ordinary ellipse area comparison by unit squares gives $\sum_{j\le t}m(j)=R t+O(\sqrt t)$ and $\sum_{j\le t}a(j)=O(\sqrt t)$ for $t\ge1$, $R=3\pi/\sqrt{23}$. Indeed each tiled region differs from its ellipse within a fixed-width annulus of area $O(\sqrt t)$ after a fixed linear map. The areas of the two ellipses are equal. Therefore
\[
 \sum_{n\le Y}(m*a)(n)\ll\sqrt Y\sum_{i\le Y}\frac{m(i)}{\sqrt i}\ll Y
\]
by dyadic summation. This argument does not require sharp periodic discrepancy.

### Dual shells

Use $K=1,2,4,\ldots$ and $K^2\le n<4K^2$ so that both forms are grouped on the same shells. Cauchy, (5) and Parseval give
\[
 \sum_{n\text{ admissible in shell}}|a(n)R_v(s(n))|
 \ll K (1+K^2/v)^{1/2}\sqrt v A_d
 \ll K(\sqrt v+K)A_d ,
\]
since each $s$ occurs at most $1+4K^2/v$ times. By (3) the total contribution of the divisor $d$ is bounded up to a constant by
\[
 A_d \sum_K\frac{L^2}v K(\sqrt v+K)
       (1+LK/v)^{-3/2}(1+\delta K/v)^{-3}.
\]
For $K\sqrt v$ the dyadic sum peaks near $\max(1,v/L)$ and is $\ll A_d\min(\sqrt v L,v\sqrt L)$. For $K^2$, bound the first decay factor by $(LK/v)^{-3/2}$ and use
$\sum_K K^{1/2}(1+\delta K/v)^{-3}\ll(v/\delta)^{1/2}$
to obtain $O(A_d v\sqrt{L/\delta})$. Now
\[
 \sum_{d\mid c}A_d\sqrt{c/d}\le\sqrt{c D_c},\qquad
 \sum_{d\mid c}A_d c/d\le c\sqrt{\sum_{j\ge1}j^{-2}}.
\]
With the smoothing cost included this proves
\[
 |S(L)|\ll\min(\sqrt{cD_c}\,L,c\sqrt L)+c^{2/3}L^{2/3}
 \qquad (L\ge\sqrt c).
 \tag{6}
\]
This completes (2). The unpaired proof can instead use $r_Q(n)\le2m(n)$, $m(n)^2\le(m*m)(n)$ by the four Euler types and $\sum_{n\le Y}(m*m)(n)\ll Y\mathcal L(Y)$. It gives a factor $\sqrt{\log(2K)}$ in the shell sum. The coupling above removes this loss.

## Passage to squarefree coefficients

Write $U(Y)=\sum_{d\le Y}u(d)$. The two elementary inputs, derived below, are
\[
 \sum_{d\le Y}u(d)/d\ll\mathcal L(Y)^{2/3},
 \qquad U(Y)\ll Y/\mathcal L(Y)^{1/3}.
 \tag{7}
\]
Set $D=\sqrt X$. By the square-divisor identity we need only sum $u(d)|S(D/d)|$ over $d\le D$, with $h$ replaced by $h(d^2\,\cdot)$, still $c$-periodic. If $X\le c^4$, the global estimate $|S(L)|\ll\sqrt{cD_c}L$ yields
$\ll D\sqrt{cD_c}\mathcal L(D)^{2/3}$ by (7), enough as $\mathcal L(X)\le4\mathcal L(c)$.

For $X>c^4$, $D/c>X^{1/4}$. In the range $\sqrt c\le L=D/d\le c$ there are $O(\mathcal L(c))$ dyadic blocks of $d$, all $d\ge D/c$. Each contributes $O(D\sqrt{cD_c}/\mathcal L(X)^{1/3})$ by (2) and (7). Below $\sqrt c$ the trivial $L^2$ instead gives an extra geometrically summable factor $L/\sqrt c$ per block. Above $c$ use blocks $2^j c\le L<2^{j+1}c$ for nonnegative integers $j$, with upper $d$ endpoint $T_j=D/(2^j c)\ge1$. Here (2) gives a factor $O(2^{-j/3})$ relative to $\sqrt c L$ and $\mathcal L(X)/\mathcal L(T_j)\ll1+j$ because $D/c>X^{1/4}$. The sum of $2^{-j/3}(1+j)^{1/3}$ converges. Finally $|q|=u$ and (7) give the alternative $O(X/\mathcal L(X)^{1/3})$. This proves (1).

## Finite input for (7)

The cube proof of [Review §3](../../digest31-review/Review.md) can be used unchanged. For the order bound alone, the following independent longer check avoids any sharp constants. The local comparisons are
\[
 (1+T)^6\preceq (1-T)^{-6},\quad
 (1+T+T^2)^3\preceq(1-T)^{-3}(1-T^3)^{-1},\quad
 (1+T^2)^3\preceq(1-T^2)^{-3},\quad
 (1+T)^3\preceq(1-T)^{-3}.
\]
All follow by multiplying nonnegative coefficientwise inequalities. The right sides are precisely the local factors of $m*m*a$ in the order principal, turn, inert and 23. This proves $u*u*u\le m*m*a$ by multiplicativity. The signed harmonic sum is $O(1)$ by Abel summation and the area estimate. The mass harmonic sum is $O(\mathcal L(Y))$ by the same estimate. Including the whole box $i,j,k\le Y$ in $ijk\le Y^3$, summing the signed variable first on the right, and applying these harmonic estimates gives
\[
 \left(\sum_{d\le Y}u(d)/d\right)^3
 \le\sum_{n\le Y^3}(m*m*a)(n)/n
 \ll\left(\sum_{j\le Y^3}m(j)/j\right)^2\ll\mathcal L(Y)^2.
\]
For the second input expand $\log d$ over exact powers and drop the coprimality condition after factoring:
\[
 \sum_{d\le Y} u(d)\log d
 \le \sum_{h\le Y}u(h)\sum_{p^j\le Y/h,\ j=1,2}u(p^j) j\log p
 \ll Y\mathcal L(Y)^{2/3}.
\]
Here $u(p^j)\le2$ and $\sum_{p\le t}\log p\ll t$ follows by bounding $\prod_{k<p\le2k}p$ by $\binom{2k}k\le4^k$ and summing over integral powers of 2. Divide by $\frac12\log Y$ above $\sqrt Y$, using $\sum_{d\le\sqrt Y}u(d)\le\sqrt Y\sum_{d\le\sqrt Y}u(d)/d$ below. Enlarging constants on $[1,2]$ proves (7). This last step also occurs in [AggregateLift](../../orb-three29/AggregateLift.md).

## Scope

The theorem controls an arbitrary bounded periodic test of $q$, not the long coupled original-inverse test. The cost is uniform across even moduli, 23-adic moduli and moduli depending on $X$. The coefficient input, the duality proof and the analytic summation are written mathematics. No new Lean declaration is asserted here.

## Further consequence of the paired second moment

The same arithmetic identity gives an asymptotic with a power error, entirely within this pair of forms:
\[
 \sum_{n\le Y} a(n)^2
 = \frac{R F_1(1)}{(1+1/23)\zeta(2)}Y + O(Y^{2/3}),
 \qquad R=\frac{3\pi}{\sqrt{23}},\quad F_1(1)=\sum_{j\ge1}a(j)/j.
 \tag{8}
\]
The constant is positive. To verify the estimate, the single-form unweighted argument in the smoothing section, with modulus 1 and $L=\sqrt Y$, gives the common lattice counts equal to their areas plus $O(Y^{1/3})$. Omission of the origin costs only a constant. Thus $S_a(Y)=O(Y^{1/3})$ and $S_m(Y)=RY+O(Y^{1/3})$ for their respective prefixes. Abel summation gives $H_a(Y)=F_1(1)+O(Y^{-2/3})$. Also $F_1(1)>0$ by the positive integral of the signed theta function at 1 in [Tao, (4)](Tao.md), or by the sharp prefix bound and finite check at 100. The integral identifies this value by the absolutely convergent series just to the right of 1 and the uniform convergence of its Abel tails as the exponent descends to 1.

With $D=\sqrt Y$, the hyperbola decomposition gives
\[
 \sum_{n\le Y}(m*a)(n)=
 \sum_{i\le D} m(i) S_a(Y/i)
 +\sum_{j\le D} a(j) S_m(Y/j)- S_m(D)S_a(D)
 =R F_1(1)Y+O(Y^{2/3}).
\]
Indeed $|a|\le m$, and $\sum_{i\le D}m(i)i^{-1/3}\ll D^{2/3}$ by dyadic summation. The tail in the leading term costs $Y D^{-2/3}$, and the corner costs $D^{4/3}$. By the local identity following (5), recover the pointwise square from $m*a$ by convolving with the function supported on $r^2$ and $23r^2$, $23\nmid r$, with respective values $\mu(r)$ and $-\mu(r)$ for the ordinary integer Möbius function. Its absolute sum weighted by $n^{-2/3}$ is bounded by $(1+23^{-2/3})\zeta(4/3)$, so both the error sum and extension of the main constant to infinity cost $O(Y^{2/3})$. The harmonic multiplier is $(1-1/23)\prod_{p\ne23}(1-p^{-2})=1/((1+1/23)\zeta(2))$. This proves (8).

For orientation the exact second moment totals from the integer enumeration in [Check.py](Check.py) at 100, 1,000, 10,000 and 20,000 are 40, 426, 4,210 and 8,413. Using the harmonic cutoff at 20,000 in the main coefficient gives about 0.42128. This last decimal is a finite approximation, not an error guarantee.


