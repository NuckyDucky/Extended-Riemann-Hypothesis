# Pairing at a fixed norm and the sine law for the surviving populations

Written argument, 31 December 2026. No Lean build for this extension. Use the normalized smooth nonnegative $W$ of [Long](../../ellipse30/Long.md), with support compact in $(e^{-c},1)$, and put $L=\log Z$. Write $m=(A+2B)/2$, $a=(A-B)/2$, $C=m-a=3B/2$ for the two full representation counts. Use $F_0,F_1$ for the series of $m,a$. The force to be bounded above is

$$
 \mathcal P(Z)=\sum_n(\Lambda_0-\Lambda_1)(n)W(n/Z),
 \qquad T_0-T_1=\mathcal P(Z)-Z .
$$

There are two results. First, up to $O_{W,w}(\sqrt Z\log^8 Z)$ the force is a short mass integral minus a sum over **odd numbers of at least three distinct prime factors at a single norm**. Every surviving full prime-power block is below $\sqrt Z$. Products of two powers of distinct primes disappear exactly. Prime squares are included in the error estimate. Second, the normalized signed populations converge in exponentially weighted $\ell^1$ to the coefficients of $\sin(\pi z)/\pi$. This gives eventual one-sided bounds for each fixed truncation and shows exactly why no fixed truncation yields the power precision in Long (5).

## What the two exclusive indicators detect geometrically

For $n>1$ a turn prime is characterized by $23\nmid n$, $A(n)=0$, $B(n)=2$, and a primitive representing vector for $B$. Indeed a turn prime has these properties. Conversely $m(n)=2$. By the prime-power laws for $m$, each split power $p^j$ contributes $j+1$, an inert power contributes one for even exponent and zero otherwise, and a power of 23 contributes one. Thus there is one split prime to exponent one. An inert prime dividing $B(x,y)$ forces $x,y$ both divisible by it, by anisotropy modulo that prime. Here 2 splits. Primitivity and $23\nmid n$ remove every possible extra factor. Finally $a(n)=-1$.

Equivalently [the checked Boolean quotient](README.md) gives $P=X^{-1}*Y$ for the indicator of these primes. In that quotient a composite with $Y(n)=1$ has an $X$ cofactor, and the signed divisor sum cancels at fixed $n$. This leaves a genuinely positive weight at each turn prime. Coefficientwise cancellation in that quotient alone cannot pay any part of the excess above the expected main term. The next pairing uses all represented products and transports the prime term to balanced composites.

## Unitary divisors

Fix $\eta>0$ with $\sup\operatorname{supp} W<e^{-\eta}$. Let $w$ be the integral from $-\infty$ to $t$ of an even smooth probability density supported in $(-\eta,\eta)$. In particular $w(t)+w(-t)=1$. Use $\omega$ for the number of distinct rational primes and define

$$
 H(n)=\sum_{\substack{dr=n\\(d,r)=1}}(-1)^{\omega(d)}w(\log(r/d)),\qquad
 C_k(Z)=\sum_{\omega(n)=k} C(n)\log n\,W(n/Z)H(n).
$$

The indivisible blocks in this sum are the full powers $p^{v_p(n)}$. For $n>1$ and even $\omega(n)$, complementary divisors have the same sign, so $2H(n)=(1-1)^{\omega(n)}=0$. For one block on the support and large $Z$, $H=1$. If a block $q$ satisfies $q^2\ge e^\eta n$ and there are other blocks, the summands including $q$ vanish and those excluding it cancel by the binomial theorem. These are exact identities on the original products.

At a prime the local logarithmic derivative gives $(\Lambda_0-\Lambda_1)(p)=C(p)\log p=3P(p)\log p$. Powers $p^j$, $j\ge2$, cost $O_W(\sqrt Z L^2)$ in replacing $\mathcal P$ by $C_1$. For example the squares cost $O_W(\sqrt Z L)$ by the trivial integer count, and the remaining powers cost $O_W(Z^{1/3} L^3)$ since $|C(p^j)|\le2(j+1)$. No prime estimate is needed here.

For each surviving $n$ with $k\ge3$, use the smallest full block $q$. Pair a subset of the remaining blocks with the subset obtained by adjoining $q$. Then

$$
 H(n)=\sum_{\substack{dr=n/q\\(d,r)=1}}(-1)^{\omega(d)}
 \left[w(\log(qr/d))-w(\log(r/(qd)))\right].
$$

The bracket is nonnegative. Whenever it is nonzero,

$$
 q\le Z^{1/3},\quad d,r<\sqrt Z,\quad |\log(r/d)|<\log q+\eta .
$$

The inequalities for $d,r$ follow from $d^2,r^2<e^\eta n$. One can therefore compute the residual using only blocks and coefficients below $\sqrt Z$, by multiplying $m$ and $a$ separately on the three coprime factors. Even $k$ is already gone. When $k$ is odd the signs on $d$ and $r$ agree. For $k=3$ the sign of $H$ is nonpositive, and $H=-2$ when each block has square at most $e^{-\eta}n$. For the sign, the three singleton terms have weight at least two in total for sufficiently large $n$ when the smallest block is large. More generally for the ordered blocks $q<u<v$, $w(\log(uv/q))=1$ for large $n$, and the two remaining singleton weights have sum at least one by monotonicity and symmetry. Thus $H=4-2\sum_{\rm singletons}w\le0$.

## The price of the unrestricted sum

Put $R=3\pi/\sqrt{23}$, $P_{ip}(T)=1-a_i(p)T+\xi_pT^2$ as in Long, $a_0=m,a_1=a$. The only unrestricted main term is

$$
 M(Z)=RZ\sum_{d<\sqrt Z}\frac{(-1)^{\omega(d)}m(d)}d
 \prod_{p\mid d}P_{0p}(1/p)
 \int_0^\infty W(x)\log(Zx)\,w(\log(Zx/d^2))\,dx .
$$

Indeed set $f_d(x)=W(x)\log(Zx)w(\log(Zx/d^2))$. It has fixed compact support and smooth seminorms $O_{W,w}(L)$ uniformly in $d$. The smooth unrestricted lattice estimate is

$$
 \sum_u a_i(u) f_d(u/t)=[i=0]Rt\int f_d+O_{W,w}(L)
$$

for every $t>0$. For $t\ge1$, apply Poisson summation on the two planar lattices to the smooth functions $f_d(Q_j(v))$, dilated by $\sqrt t$. Their nonzero Fourier terms cost $O(L)$ by four integrations by parts. The area constants agree and the origin has zero weight. For $t<1$ the sum vanishes. To require $(r,d)=1$, multiply the series of the inner variable by $\prod_{p\mid d}P_{ip}(p^{-s})$. Applying the lattice estimate at $t=Z/(de)$ for each deletion divisor $e$ costs $O(L\,4^{\omega(d)})$, since the absolute local polynomial norm is at most four. The outer weight is at most $\tau(d)$, and $4^{\omega(d)}\tau(d)\le\tau_8(d)$ by checking prime powers. Summing over $d<\sqrt Z$ gives

$$
 \boxed{\displaystyle
 \mathcal P(Z)=M(Z)-\sum_{j\ge1} C_{2j+1}(Z)+O_{W,w}(\sqrt Z L^8).}
 \tag{1}
$$

Only the lattice estimates and local Euler identities enter (1). In particular this comparison does not use a prime-number theorem.

There is an explicit finite truncation at the receiver precision. Let $\theta=49/(2J+102)$, $0<\delta<1/2+\theta$, and take
$K=\lceil(1/2-\theta+\delta)L/\log L\rceil$. The absolute cost of all $k\ge K$ is at most

$$
 2\|W\|_\infty ZL
 \sum_{k\ge K}\frac1{k!}
 \left(\sum_{p\le Z}\sum_{j\ge1}\frac{2(j+1)}{p^j}\right)^k
 \le Z^{1/2+\theta-\delta+o(1)}.
$$

Use $|H|\le2^k$, $C\le2\tau$, $1\le Z/n$ on the support, and $\sum_{p\le Z}1/p=O(\log L)$, which follows by comparison to $\log\zeta(1+1/L)$. Stirling gives the stated exponent. The error is $o(\sqrt Z\,b^{49})$ throughout the shell $b^{2J+98}\le Z\le b^{2J+102}$ for fixed $J$. Thus the one-sided problem at this precision is exactly to show

$$
 M(Z)-\sum_{3\le k<K,\ k\ {\rm odd}} C_k(Z)
 \le Z+O(\sqrt Z\,b^{49}).
$$

The remaining signed inequality is open here. Keeping only the positive contributions to the left side has the wrong main term, as the next result quantifies.

## The sine law

Write $G_Z(z)=\sum_{k\ge1} C_k(Z)z^k$. Uniformly for $|z|\le B$ with any fixed $B$, to any fixed order $N\ge1$,

$$
 \frac{G_Z(z)}Z=\frac{\sin\pi z}{\pi}
 \left(1+\sum_{j=1}^{N-1}\frac{Q_j(z)}{L^j}\right)
 +O_{N,B,W,w}(L^{-N}).
 \tag{2}
$$

The $Q_j$ are polynomials. Write $F_0(1+u)=R/u+C_0^\ast+O(u)$, distinguishing the Laurent constant from the populations. If $F_{0p}(s)=1/P_{0p}(p^{-s})$, then

$$
 Q_1(z)=-4Dz^2,\qquad
 D=\sum_p(-F'_{0p}(1))(1-1/F_{0p}(1))-C_0^\ast/R.
$$

The series is absolutely convergent. In fact the prime 2 alone contributes $6\log2$, and the other prime contributions are nonnegative. The [rational Laurent bounds](../obstruction/Moment.json) give $C_0^\ast/R<0.16$. Thus $D>3.99$.

For any fixed $\lambda>0$, Cauchy's bound on a disk of radius $B>\lambda$ gives

$$
 \sum_{j\ge0}\lambda^{2j+1}
 \left|\frac{C_{2j+1}(Z)}Z-\frac{(-1)^j\pi^{2j}}{(2j+1)!}\right|
 \ll_{\lambda,W,w} L^{-1}.
$$

There is an analogous estimate at every displayed order of (2). In particular $G_Z(1)\ll_N Z/L^N$ for every fixed $N$. Both (1) and (2) retain $M(Z)$ at the power precision, since an arbitrary fixed logarithmic saving does not justify dropping it there.

### Proof of (2)

The analytic input is the classical zero-free region and polynomial vertical growth for $F_0,F_1$ proved in [FixedK](../long/FixedK.md). In particular $F_1(1)\ne0$. No zero-free half-plane of fixed width is assumed. This proof of the shape of the signed populations uses the same classical analytic input as prime-number estimates. The combinatorial reduction (1) is independent of this step.

Use separate complex variables $1+\alpha,1+\beta$ on $d,r$. Absolute convergence on the right gives the coprime series of each row, including the weights $(-z)^{\omega(d)}z^{\omega(r)}$, as

$$
 D_i(\alpha,\beta;z)=\prod_p
 \big[1+z(F_{ip}(1+\beta)-F_{ip}(1+\alpha))\big]
 =F_i(1+\alpha)^{-z}F_i(1+\beta)^z E_i(\alpha,\beta;z).
$$

For $E_i$ multiply the local bracket by $F_{ip}(1+\alpha)^z F_{ip}(1+\beta)^{-z}$. All linear terms cancel, giving an absolutely locally uniformly convergent analytic product when both real parts exceed $-1/2$. The powers use the Euler branches. Finite local zeros of the bracket cause no division. The product is bounded uniformly on the narrower region with both real parts $\ge-1/4$ for bounded $z$. Moreover $E_i(\alpha,\alpha;z)=1$. Every fixed Taylor coefficient in $\alpha,\beta$ at the origin is polynomial in $z$, by the local exponential series and absolute convergence of the differentiated products.

Let $J(v)=\int w'(t)e^{-vt}\,dt$, $\widehat W(s)=\int W(x)x^{s-1}dx$, and
$h=(\alpha+\beta)/2$, $v=(\alpha-\beta)/2$. Use Mellin inversion of $W(x)\log(Zx)$ and bilateral Laplace inversion of $w$ on $\Re v>0$. The Jacobian $1/2$ from $(h,v)$ cancels the 2 from $1/v$. After division by $Z$ the contribution of row $i$ is

$$
 \iint e^{Lh}\big[L\widehat W(1+h)+\widehat W'(1+h)\big]
 \frac{J(v)D_i(\alpha,\beta;z)}{\alpha-\beta}\,
 \frac{d\alpha\,d\beta}{(2\pi i)^2},
 \qquad \Re\alpha=3/L,\quad\Re\beta=1/L .
 \tag{3}
$$

The $n=1$ term is zero. Both transforms and their fixed derivatives decrease faster than every power in their imaginary directions on bounded real strips. Together they give rapid decay in the maximum of the two original heights.

Here are contour details, including the diagonal pole. Truncate both heights at $T=L$. On the initial lines absolute Euler bounds are polynomial in $L$ for $|z|\le B$. In the truncated strip use the zero-free width $c_1/\log(3+T)$ with $c_1$ small. Away from zero the logarithmic derivatives are $O(\log^2(3+T))$ by [FixedK](../long/FixedK.md). Starting at real part $1+1/L$ or $1+3/L$, the Euler logarithm is $O(\log L)$. The horizontal distance across the strip is $O(1/\log L)$, giving polynomial bounds in $L$ for all the powers on these contours. Near zero remove the simple pole of $F_0$ and use the slit negative real axis for the remaining power of $\alpha$ or $\beta$.

Put $h_0=c_1/(4\log(3+T))$. Move $\beta$ first and then $\alpha$ to the paths

$$
 \beta=1/L-2\min(|y|,h_0)+iy,\qquad
 \alpha=3/L-\min(|x|,h_0)+ix .
$$

At equal heights the $\alpha$ path is always strictly farther right. At unequal heights the Lipschitz slopes and the equal-height gap give $|\alpha-\beta|\gg1/L$. The same separation holds on the horizontal closing edges during the two moves. The truncation tails and closing edges are $O_{N,B}(L^{-N})$ by rapid decay, and the parts with $\max(|x|,|y|)\ge h_0$ on the shifted paths have an additional exponential saving. This avoids crossing the diagonal or either cut.

In the remaining local integral write $A=L\alpha$, $B'=L\beta$ and denote $B'$ below by $B_1$. The paths become tilted contours from the lower left to the upper left, parameterized by $A=3-|x|+ix$ and $B_1=1-2|y|+iy$. For row 0 extract the factor $A^z B_1^{-z}$. If $g(u)=uF_0(1+u)/R$, the regular factor left over is

$$
 \Big[\widehat W(1+h)+\widehat W'(1+h)/L\Big]
 J(v)\,g(\alpha)^{-z}g(\beta)^z E_0(\alpha,\beta;z).
$$

For row 1 there is no singular power, and $g$ can instead be taken as $F_1(1+u)/F_1(1)$. Expand through order $L^{1-N}$ and extend each resulting contour integral to the full tilted rays. The Taylor remainder is $O_{N,B}(L^{-N})$ after integration, since the exponential decays in both scaled heights and the contours stay separated and away from zero. The coefficients are polynomials in $A,B_1,z$.

With $u,v_1>0$ real, the basic integral on the extended contours is

$$
 K_z(u,v_1)=\iint e^{u A+v_1 B_1}
 \frac{A^z B_1^{-z}}{A-B_1}\,\frac{dA\,dB_1}{(2\pi i)^2}
 =\frac{\sin\pi z}{\pi}\,\frac{(v_1/u)^z}{u+v_1}.
$$

Indeed integrate the sum of the two complex derivatives of the integrand. Boundary terms vanish at infinity, the diagonal derivatives cancel, and the derivatives of the powers give $-z A^{z-1}B_1^{-z-1}$. Hence $(u+v_1)K_z=z u^{-z}v_1^z/(\Gamma(1-z)\Gamma(1+z))$ by the reciprocal gamma integral on each tilted path. Reflection gives the formula, also at integers by continuity. Every polynomial insertion follows by differentiating in $u,v_1$ and setting both equal to $1/2$. Thus the entire row 1 expansion vanishes by using the core with exponent zero. Each coefficient for row 0 is a polynomial times $\sin(\pi z)/\pi$.

For the first correction $J'(0)=0$, while the derivative in $\alpha$ at the origin of $g(\alpha)^{-z}g(\beta)^z E_0$ is $zD$ and the $\beta$ derivative is its negative. The terms from $\widehat W'(1)$ cancel by homogeneity of $K_z$ of degree $-1$. The remaining insertion $zD(A-B_1)$ gives $-4Dz^2 K_z(1/2,1/2)$. This proves (2).

## One-sided consequences and limits

For fixed $r\ge1$ define $U_r=M-\sum_{j=1}^r C_{2j+1}$. Equations (1) and (2) imply

$$
 U_r-\mathcal P
 = Z\sum_{j>r}\frac{(-1)^j\pi^{2j}}{(2j+1)!}+O_{r,W,w}(Z/L).
$$

The terms of the constant tail decrease strictly, so for all sufficiently large $Z$ each odd $r$ gives an upper bound and each even $r$ a lower bound. The signs are eventual for each fixed $r$. In particular $-C_3\sim\pi^2 Z/6$, exceeding $Z$ by a fixed proportion. The compensating higher odd sum is asymptotic to $(\pi^2/6-1)Z$. This is cancellation among populations of the same arithmetic norm decomposition, with an explicit nonzero excess at every fixed truncation. The difference for any fixed $r$ dominates $\sqrt Z\,b^{49}$ in the stated shell. The expansion does not transfer the sign to the growing cutoff of (1).

There is a short independent check on the first nontrivial constant. For three macroscopic prime factors the limiting log simplex has $x+y+t=1$, all positive and below $1/2$, and $H=-2$. The ordered integral is

$$
 \int\frac{dx\,dy}{xyt}
 =2\int_0^1\left(\frac1s+\frac1{2-s}\right)(-\log(1-s))\,ds
 =\frac{\pi^2}{2}.
$$

The factor $-2/3!$ gives $-\pi^2/6$. The contour argument handles the small factors and powers that are absent from this check.

## Evidence

[Fold.py](Fold.py) enumerates both forms through 150,000 and compares the primitive detector with the prime and coefficient conditions. It checks the complement, dominant-block and smallest-block identities using an exact rational cutoff satisfying the symmetry and plateau conditions. It also numerically integrates the two tilted contours for seven complex exponents, including integers. [Fold.json](Fold.json) records 4,607 turn primes and maximum absolute quadrature error below $2.4\cdot10^{-12}$. The rational cutoff is used for the finite identities only. The quadrature tests check the limiting integrals, without certifying the asymptotic estimates.

[FoldDiscover.json](FoldDiscover.json) starts from the checked Boolean product. Its first cross-project lead supplies the inert rule for E31.Mass.prime_value at a nonsplit prime. That rule and the local trace table establish the corresponding prime mass, with the separate reciprocity calculation identifying its character. [FoldBridge.json](FoldBridge.json) confirms this path with 37,401 names and zero missing. It supplies the local condition used in the detector. The folding and contour arguments above are written extensions. [FoldHistory.json](FoldHistory.json) and [FoldEquiv.json](FoldEquiv.json) record the checked starting point. No assertion of novelty or independent transitive Lean replay is intended.
