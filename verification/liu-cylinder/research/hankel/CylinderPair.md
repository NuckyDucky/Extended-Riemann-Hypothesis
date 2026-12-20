# Two identity intervals and one split-prime reading

Let $W$ be the splitting field of $x^3-x-1$. Write $\mathcal P$ for the primes where this cubic has three distinct roots, $0<\beta\le 1/10$, $r=e^{-\beta}$ and $c=\beta(1-r)/6$. Use an admissible fixed cutoff $K\ge 23$. Define

$$
T_r(z)=\max(0,\min(z-r,1-rz)),\quad U(X)=\sum_{p>K,\ p\in\mathcal P}(\log p)T_r(X/p),\qquad
A(t)=e^{-t/2}(U(e^t)-ce^t).
$$

The question is whether completely split primes alone can measure the exponent of the optimal Frobenius correlation constant $C(T)$ in Baiying Liu's Theorem 12.2 [1]. The next limit uses just one list of samples. Its proof is written below. Lean checks the finite identities identified in the text. **An independent arithmetic upper bound on the minimum remains open.**

## The test

Fix real $a,q>0$ and a progression $m\equiv h\bmod d$ with $d\ge 1$. Put $X_m=am^q$ and use indices $S_M$ in that progression with $M\le m\le Y=M(\log M)^{4/q}$. Let

$$
V_M=\min_{b\in\mathbb R}\sum_{m\in S_M}\frac{(U(X_m)-bX_m)^2}{mX_m},\qquad
\alpha=\sup_{\zeta_W(\rho)=0,\ 0<\Re\rho<1}(\Re\rho-1/2).
$$

For either $f=A$ or $f(t)=8A(t)-\sqrt{8} A(t+\log8)$ put

$$
P_M=\sum_{m\in S_M}\frac{f(\log X_m)_+}{m},\quad
N_M=\sum_{m\in S_M}\frac{(-f(\log X_m))_+}{m},\quad J_M=\min(P_M,N_M).
$$

**Written theorem.** Each of $P_M,N_M,J_M$ has logarithmic growth rate $q\alpha$. More precisely, for any of those three choices of $B_M$,

$$
\lim_{M\to\infty}\frac{\log(1+B_M)}{\log M}=q\alpha,\qquad
\lim_{M\to\infty}\frac{\log(1+V_M)}{\log M}=2q\alpha.
$$

Consequently, with the hypotheses and definition of $C(T)$ in [1], $C(T)=o(T)$ for this field is equivalent to

$$
\forall\varepsilon>0\ \forall M_0\ \exists M\ge\max(3,M_0),\quad V_M\le M^\varepsilon .
$$

The same equivalence holds for each $B_M$. In the cubic schedule $a=1,q=3,d=1$ the minimized sum has denominator $m^4$, and the logarithmic rate is $6\alpha$. The exponent of $C(T)$ is $\alpha$ with denominator $T$ in place of $\log M$. The zero-rate case uses Artin holomorphy for this particular extension and Liu's theorem. No assertion about a general sublinear bound follows from a zero exponential rate alone.

## The interval list

Take two intervals of length $\beta$, starting at $0,t$ with $t>\beta$, both labeled by the identity. The heights $u,v e^{t/2}$ give energy $u^2+v^2$. Use Liu's admissible lists, without invoking the conditional estimate in his Corollary 9.1. Write $Q$ for his centered correlation and $E(t)$ for its value at $u=v=1$.

Only a forward overlap contributes. At $n=p^j$ it requires $\operatorname{Frob}_p^j=e$. With $X=e^t$ its integral at unit normalized heights equals

$$
e^{t/2}\int_{[t,t+\beta)\cap[\log n,\log n+\beta)}e^{-w}dw
=\frac{T_r(X/n)}{\sqrt X}
=\frac{H_\beta(t-\log n)}{\sqrt n},
\quad H_\beta(w)=e^{-|w|/2}(1-e^{-(\beta-|w|)_+}).
$$

Multiply the uncentered sum by $uv$ and subtract $c(u+ve^{-t/2})(u+ve^{t/2})$. Thus $Q=uvE(t)-c(u-v)^2$. For nonnegative heights the optimal positive quotient at this separation is $E(t)_+/2$, since $2uv\le u^2+v^2$ with equality for equal normalized heights. In particular

$$
E(t)=A(t)+R(t)-c(2+X^{-1/2}),\qquad
R(t)=\frac1{\sqrt X}\sum_{\substack{p>K,\ j\ge2\\ \operatorname{Frob}_p^j=e}}\log p\,T_r(X/p^j).
$$

Chebyshev's bound makes the squares cost $O(\sqrt X)$ before normalization and the higher powers together $O(X^{1/3}\log(2X))$. Hence $0\le R(t)\ll1$. At $r=15/16,\ K=23,\ X=6^4$ the split primes are $1231,1319$ and the transposition at $37$ contributes through $37^2$. The split reading loses a finite correction even in this small example. See [energy and tent](CylinderPair.lean).

## Three ways to read the same prime

For $p>23$ the sextic $g(t)=(t^3-3t)^2+23$ has a root in $\mathbb F_p$ exactly when the cubic splits there. Each root encodes an ordered triple. The maps are

$$
(a,b,d)\longmapsto t=a-b,\qquad d=\frac{3}{1-t^2},\qquad
a=\frac{-d+t}2,\quad b=\frac{-d-t}2 .
$$

Indeed $a+b=-d$ and $ab=d^2-1$ imply $t^2=4-3d^2$ and $d(1-t^2)=3$. Then $t^3-3t=(a-b)(b-d)(d-a)$ squares to the discriminant. In reverse $(4-t^2)(1-t^2)^2=27$ gives $3d^2=4-t^2$, then $d^3-d=1$. Expanding the three linear factors recovers the cubic. The discriminant excludes repetitions. There are exactly six orderings in the split case. For $p=59$, $t=9$ gives $(13,4,42)$. See [decoder](CubicSextic.lean), [order](SexticOrder.lean) and [finite costs](SexticFit.lean).

Let $A_0,A_1$ count integral representations by $x^2+xy+6y^2$ and $2x^2+xy+3y^2$ respectively. The [splitting law](FullTurn.md) gives pairs $(4,0),(0,0),(0,2)$ for identity, transposition and three-cycle. Hence the split indicator is each of $A_0(p)/4$, $(A_0(p)-A_1(p))_+/4$ and the number of sextic roots divided by six. The first form also gives $4p=(2x+y)^2+23y^2$.

Writing $D(Y)=\sum_{p>K,\ p\in\mathcal P}\log p\,(Y/p-1)_+$, the three depths are

$$
U(X)=D(rX)-(1+r)D(X)+rD(X/r).
$$

The difference of representation counts returns after three doublings. The one-turn signal $(8U(X)-U(8X))/\sqrt X$ removes every linear centering term. This is $8A(t)-\sqrt{8} A(t+\log8)$. See [ellipse readings](CylinderPairPaint.lean) and [one turn](CylinderPairTurn.lean).

## Measuring both signs and fitting a slope

For central $\epsilon^3=0$ use a factor $1+\epsilon u$ per stroke. Multiply in order for $u,v,-u,-v$ with $u=x\mathbf i$ and $v=(\sqrt{3}y\mathbf j+|y|\mathbf k)/2$. Direct expansion gives the second coefficient

$$
-u^2-v^2+uv-vu=x^2+y^2-x|y|\mathbf j+\sqrt{3}xy\mathbf k .
$$

Since each rectangle closes, coefficients add. Rectangles $(\sqrt{w_m},\sqrt{w_m} f_m)$ give $-Q_j=P+N$ and $Q_k/\sqrt{3}=P-N$ at weights $w_m=1/m$. For the slope scan take instead $(\sqrt{w_m}x_m,\sqrt{w_m}y_m)$, $x_m=\sqrt{X_m}, y_m=U(X_m)/x_m$. With $D=\sum w_mx_m^2>0$ and $H=Q_k/\sqrt{3}$ we obtain

$$
b_*=H/D,\quad V=Q_{\rm re}-D-H^2/D,\qquad
L(b)=\sum w_m(y_m-bx_m)^2=V+D(b-b_*)^2.
$$

For $f_m=y_m-cx_m$ and $W_0=\sum w_m$,

$$
J^2/W_0\le V\le \sum w_m f_m^2 .
$$

In fact $b\le c$ leaves the positive part of the original residual bounded by $|y_m-bx_m|$. For $b\ge c$ use the negative part. Apply Cauchy–Schwarz at the minimum. The upper bound takes $b=c$.

At budget $B>0$ the surplus $\Delta=D(B-V)$ gives the two boundary slopes $(H\pm\sqrt\Delta)/D$ when nonnegative. The residual vector of squared length $B$ rescales to the transverse radius in the Dottie construction. This is an exact test for one row. A uniform area bound over a whole region is a separate question. When pooling overlapping rows, add the two coefficients and subtract the intersection coefficient before computing the slope.

See [the ordered product](PaintBlock.lean), [slope and surplus](QuaternionFit.lean), [pooling](QuaternionPool.lean), [the Dottie row](DottieBlock.lean) and [the fixed pairs](QuaternionSphere.lean).

## Proof of the limits

This specializes [short windows](../prime-lists/ShortWindows.md) and the [earlier passage to a grid](../prime-lists/IntegerRuns.md). The ingredients about zeros are used to identify what the test measures. The [direct smoothing argument](CylinderCell.md) has a different hypothesis and does not use a zero expansion.

### The modes

Write $\chi(n)=(n/23)$ for the quadratic character and $\sigma$ for the standard representation of $S_3$. The identity
$\zeta_W(s)=\zeta(s)L(s,\chi)L(s,\sigma)^2$ uses the regular character. The standard representation is induced from a nontrivial character of the cyclic group of order three. Thus its Artin function is entire by abelian class field theory and induction. This also gives the holomorphy needed for the last appeal to [1].

With $z=\rho-1/2$, Liu's equation (22) [1, p. 45] applied at the identity, and the bounded correction above, give for $t\ge1$

$$
A(t)=-\frac16\sum_\rho W_\beta(z)e^{zt}+O(1),\qquad
W_\beta(z)=\prod_{\pm}\frac{1-e^{-\beta(1/2\pm z)}}{1/2\pm z}.
$$

Count nontrivial zeros with multiplicity. The multiplier has no zero in $|\Re z|<1/2$ and is $O_\beta((1+|\Im z|)^{-2})$ in the closed strip. The turn adds a factor $8-\sqrt{8}\,8^z$, also nonzero in the open strip. Group repeated exponents and put all terms with $\Re z\le0$ into the bounded remainder. The unit-height count $O_W(\log(2+|n|))$ of zeros [1, p. 42] yields

$$
f(t)=\sum_{z\in\mathcal Z} a_z e^{zt}+O(1),\qquad
0<\Re z\le\alpha,\quad a_z\ne0,\qquad
\sum_{z\in\mathcal Z}|a_z|(1+|z|)^{1/2}<\infty.
$$

This holds on the whole real line since both sides without the remainder are bounded for $t\le1$. The set consists of distinct exponents. If $\alpha>0$, the supremum of their real parts is $\alpha$. If $\alpha=0$, the sum is empty.

### A positive kernel and an isolating kernel

For $u_n=\pi n^2 e^{2v}$ take

$$
\begin{aligned}
k_0(v)&=e^{v/2}\sum_{n\ge1}(4u_n^2-6u_n)e^{-u_n},\\
k_1(v)&=2e^{3v/2}\sum_{n\ge1}n\chi(n)e^{-u_n/23},\\
k_2(v)&=e^{v/2}\eta(i e^v/\sqrt{23})\eta(i\sqrt{23}e^v).
\end{aligned}
$$

Here $\eta$ is Dedekind's eta function. For evenness use Jacobi inversion after applying $\partial_v^2-1/4$ to $e^{v/2}\sum_{n\ge1}e^{-u_n}$, the odd theta transformation with Gauss sum $i\sqrt{23}$, and $\eta(i/y)=\sqrt y\,\eta(iy)$ respectively. For $v\ge0$ every summand of $k_0$ is positive. For $k_1$ the first four character values are one. At $u=\pi e^{2v}/23$ the absolute tail from five relative to the first term is at most

$$
\int_4^\infty t e^{-u(t^2-1)}\,dt=e^{-15u}/(2u)<0.48,
$$

since the integrand decreases there. The eta product is positive. Use $\widehat k(z)=\int e^{-zv}k(v)\,dv$. By evenness we can use the positive exponent. Mellin integration, first at $\Re s>1$ for $s=1/2+z$, gives respectively

$$
\frac{s(s-1)}2\pi^{-s/2}\Gamma(s/2)\zeta(s),\quad
(23/\pi)^{(s+1)/2}\Gamma((s+1)/2)L(s,\chi),\quad
(\sqrt{23}/(2\pi))^s\Gamma(s)L(s,\sigma).
$$

The last formula uses the weight-one form $\eta(\tau)\eta(23\tau)$ of this cubic [2]. The rapidly decreasing tails give continuation to all $z$. In particular the positive kernels rule out a growing real mode.

Let $g$ be the convolution of the three kernels normalized to mass one. Its transform vanishes on $\mathcal Z$. As $v\to+\infty$ the kernels are comparable to $\exp(a_iv-b_i e^{p_i v})$ with triples

$$
(9/2,\pi,2),\quad(3/2,\pi/23,2),\quad(1/2,2\pi/\sqrt{23},1).
$$

These follow from the leading terms. When $v=v_0+v_1+v_2$ at least one of $2|v_0|,2|v_1|,|v_2|$ is at least $|v|/2$. Keep half its decay and use boundedness and integrability for the rest. Thus $g(v)\ll\exp(-c_0 e^{|v|/2})$ with $c_0>0$.

At any fixed $z_*\in\mathcal Z$ divide out every zero there in each transform. A single division, for $\widehat k(z_*)=0$, replaces $k$ by

$$
h(v)=e^{z_*v}\int_{-\infty}^v e^{-z_*u}k(u)\,du
=-e^{z_*v}\int_v^\infty e^{-z_*u}k(u)\,du .
$$

Indeed $h'-z_*h=k$. If $|k|\ll k_i$ then $|h|\ll k_i$. For large positive $v$ use the right tail and

$$
k_i(v+w)/k_i(v)\ll\exp((a_i-b_i p_i e^{p_i v})w)\quad(w\ge0).
$$

Even after multiplication by $e^{|\Re z_*|w}$ its integral stays bounded. Reflect for the other tail and use strict positivity on compact sets. This justifies integration by parts and repeated division. Convolve the resulting three factors with the same normalization to get $h_*$. It satisfies $|h_*|\le C_*g$ and $\widehat h_*=\widehat g/(z-z_*)^\nu$ with the removable singularity filled, where $\nu$ is the order at $z_*$. It detects exactly that exponent among the selected modes, including when factors have a common zero.

### From both signs to every progression

The upper bound follows from $|f(t)|\ll1+e^{\alpha t}$ and $W_0\le1+\log(Y/M)$, using the upper bound on $V$ above. This also settles $\alpha=0$. Assume $\alpha>0$. By absolute convergence

$$
(g*f)(T)=O(1),\qquad
(h_* * f)(T)=a_{z_*}\widehat h_*(z_*)e^{z_*T}+O_{z_*}(1).
$$

By domination and $2(\pm f)_+=|f|\pm f$,

$$
2(g*(\pm f)_+)(T)\ge C_*^{-1}|(h_* * f)(T)|-O(1)\gg_{z_*}e^{(\Re z_*)T}
$$

for each sign and all sufficiently large $T$. Let $T,L$ be midpoint and half-length of the interval from $\log(a(2M)^q)$ to $\log(a(Y/2)^q)$. Then $T=q\log M+2\log\log M+\log a$ and $L=2\log\log M-q\log2$. Since $e^{L/2}\asymp_q T$, the discarded tails $|v|>L$ in either positive convolution are

$$
\ll e^{\alpha T}\int_{|v|>L}g(v)(1+e^{\alpha|v|})dv\ll e^{(\alpha-c_1)T}
$$

for some $c_1>0$ independent of the chosen mode. Fix arbitrarily small $0<\eta<\min(q\alpha/2,1/6)$, then choose $\Re z_*>\max(\alpha-c_1/2,\alpha-\eta/(2q))$. For each sign there is a point $u$ in the inner interval with signed reading at least $M^{q\alpha-\eta}$. This does not require a rightmost zero.

The half-moment summability gives $|f(u+w)-f(u)|\ll1+e^{\alpha u}|w|^{1/2}$ for $|w|\le1$, by bounding $|e^{zw}-1|\ll\min(1,|zw|)$. Since $e^{\alpha u}\ll M^{q\alpha}(\log M)^{4\alpha}$, each signed reading stays above half its threshold on $|w|\le M^{-6\eta}$ for large $M$. Writing $m_0=(e^u/a)^{1/q}$, the interval

$$
[m_0e^{-M^{-6\eta}/q},\,m_0 e^{M^{-6\eta}/q}]
$$

lies in $[M,Y]$ and contains $\gg_{q,d}M^{1-6\eta}$ members of the progression. Each has weight at least $1/Y$. Thus $J_M\gg M^{q\alpha-7\eta}(\log M)^{-4/q}$. Let $\eta$ tend to zero and apply $J_M^2/W_0\le V_M$ for $f=A$. This proves all the limits. The equivalence in the opening section follows from Theorem 12.2 and Corollary 12.4 of [1] with the holomorphy established above.

## Sources

1. B. Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, Hexagon 2612.02665v2, pp. 30 and 41–45.
2. N. C. Ng, [*Limiting Distributions and Zeros of Artin L-Functions*, Example 3.5.6](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55).
3. J.-P. Serre, [*Lectures on N_X(p)*, Section 2.1.2](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=16).
