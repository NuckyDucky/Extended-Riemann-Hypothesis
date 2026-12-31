# Stretched-exponential cancellation by a finite inverse expansion

Written proof, 31 December 2026. Use $a,b,u,m,q,c,h,D_c$ as in [Dual](Dual.md). Write $\partial f(n)=f(n)\log n$, with Dirichlet convolution denoted by $*$ and unit $1_*$. Put $\Lambda_1=b*\partial a$, in the convention of [EllipseInverse30](../../ellipse-inverse30/EllipseInverse30.lean). The only arithmetic hypothesis is the multiplicative table there and in [Review §2](../../digest31-review/Review.md). The lattice estimate and analytic inputs are derived in [Dual](Dual.md). The argument is for a **sharp cutoff**, works for every bounded periodic table, and needs no zero-free region. All implicit constants are independent of $c$, $h$ and $X$ unless marked.

**Theorem.** For some $\kappa>0$, every $X\ge2$ and every $c$-periodic $h$ of modulus at most one, with $L=\log X$,
\[
 \left|\sum_{n\le X}f(n)h(n)\right|
 \ll\sqrt{c D_c}\, X\exp(-\kappa L^{1/6})
 \qquad(f=b,\Lambda_1).
 \tag{1}
\]
Consequently there exists $\kappa'>0$ such that
\[
 \left|\sum_{n\le X}q(n)h(n)\right|
 \ll c\sqrt X\exp(-\kappa' L^{1/6}).
 \tag{2}
\]
For any fixed $\epsilon>0$ the right side in (2) can be replaced by
$O_\epsilon(c^{1/2+\epsilon}\sqrt X\exp(-\kappa_\epsilon L^{1/6}))$ for some $\kappa_\epsilon>0$, by the uniform bound in Dual. In particular there is arbitrary fixed logarithmic saving for every polylogarithmic period, even with a sharp cutoff. If one uses only the elementary signed lattice estimate $|S(X)|\ll c\sqrt X$ in place of the dual argument, (1) still holds with $c$ replacing $\sqrt{cD_c}$. The transfer to (2) needs a saving over the square-root bound for $a$, available by the Fourier argument in Dual.

This result concerns the signed channel. The corresponding mass inverse has no absolute mean saving of the type used here. Also $\exp(-\kappa L^{1/6})$ tends to zero more slowly than any $X^{-\eta}$ for fixed $\eta>0$. Thus the argument does not meet the one-sided coupled power target of [Long](../../ellipse30/Long.md).

## Inputs and their uniformity

For every $T\ge1$ and integer $k>0$,
\[
 \left|\sum_{n\le T} a(n)h(kn)\right|\ll\sqrt{cD_c}\sqrt T,\quad
 U(T)=\sum_{d\le T}u(d)\ll\frac{T}{\log(2T)^{1/3}},\quad
 \sum_{n\le T}\frac{|a(n)|}n\ll\log(2T)^{2/3}.
 \tag{3}
\]
The first uses [Dual (2)](Dual.md), since $h(k\,\cdot)$ remains $c$-periodic. The second uses Dual (7). For the third, let $w$ be multiplicative with $w(p)=0$ and $w(p^j)=m(p^j)$ for $j\ge2$. At each prime power $|a|\le u*w$ since $u(p)=|a(p)|$ and $m\ge|a|$. Also $m(p^j)\le j+1$ by the table, so $\sum w(n)/n$ is finite by the product bound with local factors $1+O(p^{-2})$. Apply the harmonic estimate for $u$ in Dual (7).

For $0<\theta\le1$ and $Y\ge2$ we will use
\[
 \sum_{d\le Y}u(d)d^{\theta-1}
 \ll \frac{Y^\theta}{\theta\log(2Y)^{1/3}}.
 \tag{4}
\]
Above $\sqrt Y$ this follows by dyadic summation of $U$, using $\sum_{j\ge0}2^{-j\theta}\ll1/\theta$. Below $\sqrt Y$ use $Y^{\theta/2}\sum_{d\le\sqrt Y}u(d)/d\ll Y^{\theta/2}\log(2Y)^{2/3}$. This is absorbed since $\theta\log(2Y)\exp(-\theta \log Y/2)$ is bounded uniformly. No dependence on $\theta$ other than that displayed is allowed in (4).

## Exact balanced identities

Take an integer $r\ge2$ with $Y=X^{1/r}\ge2$. Put $M(d)=b(d)\mathbf 1_{d\le Y}$. Since $1_*-a*M$ vanishes on $[1,Y]$, its $r$-fold Dirichlet convolution power vanishes through $Y^r=X$ inclusively. Multiply the resulting truncated binomial identity by $b$ or $\Lambda_1$. As $a*b=1_*$,
\[
 f=\sum_{j=1}^r(-1)^{j+1}\binom rj M^{*j}*g_j
 \qquad\text{through }X,
 \quad
 g_j=
 \begin{cases}
 a^{*(j-1)} & f=b,\\
 a^{*(j-1)}*\partial a & f=\Lambda_1 .
 \end{cases}
 \tag{5}
\]
This is the finite balance in [AggregateLift](../../orb-three29/AggregateLift.md) applied before smoothing, with the inverse itself as an additional consumer. The proof below keeps constants uniform as $r$ grows. Merely letting $r$ grow in a fixed-order estimate with unspecified constants would be insufficient.

## The maximum inner coordinate

In the $j$th term there are $j$ outer coordinates $d_i\le Y$ and $\ell=j-1$ or $j$ inner ones $n_i$, with coefficients $a(n_i)$, at most one logarithmic weight and total product at most $X$. For $\ell=0$ one has $j=1,f=b$, and the term costs at most $rU(Y)\ll rY$. Otherwise divide the tuples according to the **first** coordinate attaining the maximum inner value, and then the unique nonnegative integer $h_0$ with that maximum in $[e^{h_0},e^{h_0+1})$. Put $t=1+h_0$, $D=\prod d_i$, and $P$ the product of all other inner coordinates. For fixed outer and other inner coordinates, the chosen coordinate ranges over one interval of integers, with strict or weak comparisons according to the tie rule, truncated at $V=X/(DP)$. Nonemptiness implies $V\ge e^{h_0}$. The periodic weight on this variable is $h(DP\,\cdot)$.

Put $\theta=1/(4t)$. By (3), subtracting two prefixes and using partial summation if the logarithm lies here, the sum over the chosen coordinate costs at most
\[
 C(1+L)\sqrt{cD_c}\sqrt V
 \le C(1+L)\sqrt{cD_c}\left(\frac{X}{DP}\right)^{1-\theta}e^{-h_0/4}.
\]
This includes the possible logarithm on another coordinate by using the factor $1+L$ only once. The inequality follows from $1/2-\theta\ge1/4$ and $V\ge e^{h_0}$. Extend the resulting nonnegative bound to every tuple of outer coordinates up to $Y$ and other inner coordinates up to $e^t$. Each outer sum costs $C Y^\theta t/(\log Y)^{1/3}$ by (4). Each remaining inner sum costs at most $C t^{2/3}$ by (3), since $n^\theta\le e^{1/4}$ in that range. As $X^{1-\theta}Y^{j\theta}=X\exp(-(r-j)L/(4rt))$, the contribution for fixed $j,t$, **before** the binomial factor, is at most
\[
 Cj(1+L)\sqrt{cD_c}\,X
  \exp\!\left(-\frac{t}{4}-\frac{(r-j)L}{4rt}\right)
 \left[C_1 t^{5/3}(r/L)^{1/3}\right]^j .
 \tag{6}
\]
The factor $j$ covers the choice of the maximum coordinate. All constants are absolute.

## Summing variable orders

Reserve $e^{-t/16}$ for summation in $t$. Use
$\sup_{t>0} \{t^{5j/3}e^{-t/8}\}\le(C_2j^{5/3})^j$
and
$t/16+(r-j)L/(4rt)\ge\frac14\sqrt{(r-j)L/r}$.
After summation over $t$ the remaining factor in (6), apart from $Cj(1+L)\sqrt{cD_c}\,X$, is bounded by
\[
 \exp\!\left(-\frac14\sqrt{(r-j)L/r}\right)
 \left[C_3 (r^6/L)^{1/3}\right]^j .
\]
Choose $r=\lfloor \alpha L^{1/6}\rfloor$ with a fixed $\alpha>0$ so small that $C_3\alpha^2\le1/64$. For large $X$ this has $r\ge2$, $Y\ge2$. For $j\ge r/2$ the bracket power is at most $8^{-r}$. For $j<r/2$ the exponential is at most $\exp(-\sqrt{L/2}/4)$. Thus even after summing the binomial weights with total at most $2^r$ and absorbing $r(1+L)$, one gets (1) for a fixed $\kappa>0$. Also $rY\le r\sqrt X$ for the exceptional empty inner product. Adjust the absolute constant on the remaining bounded range by $|h|\le1$. This proves (1).

## Squarefree transfer

Let $D=\sqrt X$, $H=\exp(\beta L^{1/6})$ for a sufficiently small fixed $\beta>0$. We may assume $H\le X^{1/4}$. In $q(n)=\sum_{d^2k=n}b(d)a(k)$ first take $d\le D/H$. With $R=D/d$, Dual (6) gives the bound $O(cR^{2/3})$ for the inner sum against $h(d^2\,\cdot)$ when $R\ge\sqrt c$, using $R\ge1$. When $R<\sqrt c$ the trivial bound $O(R^2)$ is also $O(cR^{2/3})$ since $R^{4/3}\le c$. Dyadic summation of $U(y)\ll y$ gives
\[
 \ll cD^{2/3}\sum_{d\le D/H}u(d)d^{-2/3}\ll cD H^{-1/3}.
\]
For $d>D/H$ exchange the sums. Then $k\le H^2$, and the inner sum is over $D/H<d\le D/\sqrt k$ with periodic weight $h(kd^2)$. Both endpoints are at least $X^{1/4}$. By (1), subtracting the two prefixes costs
$O(\sqrt{cD_c}\,D k^{-1/2}\exp(-\kappa 4^{-1/6}L^{1/6}))$.
Since $\sum_{k\le H^2}|a(k)|/\sqrt k\ll H$ by $|a|\le m$ and the elementary mass bound, the total is absorbed in (2) by taking $\beta<\kappa 4^{-1/6}$ and using $D_c\le c$. This proves (2).

Finally take the geometric mean of (2) with weight $\min(\epsilon,1/2)$ and Dual (1) with the complementary weight. Since $D_c\le 1+\log c$, the modulus cost is $O_\epsilon(c^{1/2+\epsilon})$, and the exponential retains a positive constant depending only on $\epsilon$.

## A longer route for fixed logarithmic gains

One can pass from the $\Lambda_1$ bound alone to $|\sum_{n\le X}b(n)h(n)|\ll_A c X/\log(2X)^A$ for any fixed $A>0$, using the exact identity $\partial b=-b*\Lambda_1$ obtained by differentiating $a*b=1_*$. This gives a useful check on the inverse argument and a reusable transfer when a balanced identity is unavailable.

Let $B_h(x)=\sum_{n\le x}b(n)h(n)$. By strong induction on the integer cutoff prove $|B_h(x)|\le Kc x/\log(2x)^A$ for all weights simultaneously. In using this for noninteger smaller cutoffs one may enlarge $K$ on an initial compact interval and use monotonicity of $x/\log(2x)^A$ thereafter. At an integer $x$,
\[
 B_h(x)\log x=\int_1^x B_h(t)\,\frac{dt}{t}
          -\sum_{nd\le x}\Lambda_1(n)b(d)h(nd).
\]
The integral costs $O_A(K c x/\log(2x)^A)$ by induction and splitting at $\sqrt x$. For $n\le x^\eta$ the convolution costs at most
\[
 K c x \log(2x)^{-A}(1-\eta)^{-A}
 \sum_{2\le n\le x^\eta}|\Lambda_1(n)|/n.
\]
Here $\Lambda_1(1)=0$, and the sum is at most $C\eta\log x$ for $x^\eta\ge2$. Indeed the local polynomial table gives $|\Lambda_1(p^j)|\le2\log p$ and zero elsewhere by the logarithmic derivative of the formal product. The Chebyshev estimate and dyadic summation suffice for exponent one, while the higher powers are absolutely summable after division by $n$. Choose fixed $\eta\in(0,1/2)$ with $C\eta(1-\eta)^{-A}<1/4$. For $n>x^\eta$ sum first in $n$ for each $d\le x^{1-\eta}$, subtracting endpoints. The $\Lambda_1$ estimate (1) with $\sqrt{cD_c}\le c$ gives $O(c x\mathcal L(x)^{2/3}e^{-\kappa(\eta\log x)^{1/6}})$ in total by the harmonic estimate for $u$, where $\mathcal L(x)=\log(2x)$. This is $o_A(c x\log x/\mathcal L(x)^A)$, so the induction closes once $K\ge1$ covers a sufficiently long initial segment. The same argument works with $\sqrt{cD_c}$ replacing $c$. The direct proof gives the stronger stretched exponential without this induction.

**Evidence.** This is written mathematics. No Lean formalization or matrix award is asserted. The estimates apply to periodic weights on the original individual coefficients, including the full prime-power row for $\Lambda_1$. They do not price the mass fluctuation, the positive-part mask or the one-sided coupled long test.

