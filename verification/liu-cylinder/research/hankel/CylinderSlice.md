# One compact signed sum for all smooth dilations

Choose a ratio $\rho=e^\beta$ with $0<\beta\le1/10$. For example, $\rho=16/15$ gives $\rho^7=1.5710900031\ldots$. All coefficients below are fixed before examining the primes. The real variable $X$ moves along the prime cylinder. The signed reading uses **only first powers in $X<p<\rho^7 X$**.

There are two results here. The first is an estimate with a hypothesis on the arithmetic. It works for general bounded nonnegative prime weights. The second identifies the growth on the completely split primes of $W$, the splitting field of $x^3-x-1$. The missing independent arithmetic estimate is stated at the end.

## A finite sum

Use the function in Liu's Lemma 115.A, with the normalization of [the smooth increment calculation](CylinderCell.md#one-fixed-width). Write

$$
F(y)=\begin{cases}
3y-\frac43y^2+\frac14y^3,&0<y\le1,\\
4-(\log y+25/12)/y,&y\ge1,
\end{cases}
\qquad Z(X)=\sum_p a(p)\frac{\log p}p F(X/p).
$$

Assume $0\le a(p)\le1$ and $\sum_{p\le z}a(p)\log p=\lambda z+o(z)$. The series converges absolutely since $F(y)=O(y)$ at zero. Let $E=(-1,-1,0,1,2,3)$, with multiplicities, and use

$$
P(z)=\prod_{a\in E}(z-\rho^a),\quad
W_7(z)=-(z-1)P(z)=\sum_{j=0}^7 c_jz^j,\qquad (Tg)(y)=g(\rho y).
$$

Apply the differences to the positive argument of $F$ before changing to the log coordinate. Set

$$
B(u)=-[P(T)F](e^{-u}),\quad
H(u)=B(u-\beta)-B(u)=\sum_{j=0}^7 c_j F(\rho^j e^{-u}).
$$

Our reading is

$$
D(X)=\sqrt X\sum_{X<p<\rho^7 X}a(p)\frac{\log p}p H(\log(p/X))
=\sqrt X[W_7(T)Z](X).
\tag{1}
$$

For $p\ge\rho^7 X$ all eight terms use the polynomial branch. Its powers $1,2,3$ occur in $E$. For $p\le X$ all eight terms use the other branch. The roots $1,\rho^{-1},\rho^{-1}$ remove the constant and both terms of the form $y^{-1}(A+B\log y)$. The two branches agree at the boundary. This proves (1) including strict endpoints. Lean checks the [support](LiuSlice.lean) and [finite reduction](LiuSliceSeries.lean). Since $P(1)=0$, the difference annihilates any centering constant in $Z(\rho X)-Z(X)$.

## The comparison

**Theorem 1.** Fix $a_0>0$, $0<s\le12$ and an integer $N\ge0$. The following estimates are equivalent, with the same $N$.

* For every sufficiently large integer $m$, $|D(a_0 m^s)|\ll (1+\log m)^N$.
* Uniformly for $X\ge1$ and $d\ge1$,

$$
|Z(dX)-Z(X)-4\lambda\log d|\ll X^{-1/2}(1+\log X)^N.
\tag{2}
$$

The first estimate can be restricted to any one fixed infinite arithmetic progression, with constants allowed to depend on that progression. The continuous equivalence between (1) and (2) uses only the ordinary limiting behavior of fixed increments. The powers through twelve come from recovering intermediate readings. [Lean checks the continuous comparison](LiuSliceBudget.lean) with explicit series and tail hypotheses. The proof of sampling below is written.

### Reversing the differences

Write $E_d(X)=Z(dX)-Z(X)-4\lambda\log d$. For each fixed $d\ge1$ this is bounded on $X>0$ and tends to zero at infinity. For the limit, rescale the prime measures in the density hypothesis, using

$$
\int_0^\infty (F(dy)-F(y))\,dy/y=4\log d.
$$

The integral follows by logarithmic translation and the limits $F(0+)=0$, $F(+\infty)=4$. On compact ratio intervals the rescaled measures converge against continuous functions by approximation with step functions. The tails on successive dyadic shells are bounded by $O_d((1+n)2^{-n})$ by Chebyshev and the two formulas for $F$. At zero $Z(X)=O(X)$, and on bounded intervals the series has a summable majorant. These facts do not prescribe a rate for the density limit.

Use
$V(X)=X^{-1/2}(4N+1+\max(0,\log X))^N$.
Then $V(dX)\le d^{-1/4}V(X)$ for $d\ge1$ by $1+t\le e^t$, and $V(X/\rho)\le\sqrt\rho V(X)$. On bounded functions $g$ tending to zero at infinity, each factor of $P(T)$ preserves **and reflects** the bound $O(V)$. Indeed if $(T-b)g=h$ then

$$
g(X)=-\sum_{k\ge0}b^{-k-1}h(\rho^k X)\quad(b\ge1),\qquad
g(X)=\sum_{k\ge1}b^{k-1}h(X/\rho^k)\quad(b=\rho^{-1}).
$$

The indicated tails vanish by the limit at infinity and by boundedness respectively. The majorants are geometric. All intermediate differences are bounded and vanish at infinity. The [factor reversal](LiuSliceBound.lean) and [uniform transfer](LiuSliceTransfer.lean) formalize these steps. The finite sum in (1) vanishes for sufficiently small $X$, and is bounded on compact intervals. Thus a continuous estimate $|D(X)|\ll(1+\log X)^N$ for large $X$ implies $P(T)E_\rho=O(V)$ on all positive $X$ and then $E_\rho=O(V)$.

Finally $(T-1)E_d(X)=E_\rho(dX)-E_\rho(X)$ is $O(V(X))$ with a constant independent of $d$. Iterate the forward formula with $b=1$. Only the terminal limit is taken separately for each $d$. The resulting bound is uniform. Conversely apply the finite differences to (2) at $d=\rho$ and use (1).

### Which primes determine the interpolation error?

Let $X_0=a_0m^s$. For a progression of step $b$ put $v_i=(1+ib/m)^s$ for $0\le i\le5$. Thus $1=v_0<\cdots<v_5$, $h=v_5-1\asymp 1/m$ and the spacings are comparable to $h$. Interpolate

$$
J(v)=\sqrt v\,D(X_0 v)
$$

at these six nodes in the space spanned by $1,v,v^2,v^3,v^4,\log v$. This choice reproduces both branches of $vF(v/y)$ for every fixed $y>0$ as long as one branch applies on the whole interval. In particular **the noncrossing primes give zero error exactly**.

For $1\le x\le v_1$ let $L_xg=g(x)-\sum_i l_i(x)g(v_i)$ denote the error. Cramer's rule gives $l_i(x)$ equal to the ordinary degree-five Lagrange weight times the ratio of two fifth divided differences of $\log$. In the numerator replace $v_i$ by $x$. The denominator uses the original nodes. This follows by factoring the Vandermonde determinant out of the determinant with last column $\log v$. For distinct nodes the divided difference equals $1/(5\xi^5)$ for some $\xi$ between them, by five applications of Rolle's theorem. Use continuity at the endpoints. Consequently $|l_i(x)|\ll1$ uniformly.

There is also an exact formula for the change of branch. If $F_-,F_+$ denote the displayed low and high expressions extended to positive arguments, then

$$
G(y)=y(F_-(y)-F_+(y)),\qquad
G'(y)=\frac{(y-1)^4}{y},\qquad
5\theta G(y)=(y-1)^5,
\tag{3}
$$

where $\theta$ lies between $1$ and $y$. Differentiate and use Cauchy's mean value theorem with $(y-1)^5$, taking $\theta=1$ at equality. This [identity is formalized](LiuSliceEdge.lean). Subtract the low expression across the entire interval and apply (3) to the changed part. Thus for $R_x(y)=L_x[v\mapsto v F(v/y)]$,

$$
R_x(y)=0\quad(y\notin(1,v_5)),\qquad |R_x(y)|\ll h^5.
$$

In fact $R_x(y)>0$ for $1<x<v_1$ and $1<y<v_5$. Here is a proof of the sign. Denote by $I$ the six-node interpolant. The function $U(v)=v^5-I[v^5](v)$ has at most six zeros with multiplicity because $v^5 U^{(5)}(v)=120v^5-C$ has at most one. Its six prescribed zeros are simple, and it is positive at large $v$, so $U(x)<0$. Write $g(v)=vF(v/y)$ and suppose $R_x(y)\le0$. With $c=R_x(y)/U(x)\ge0$ the function $A=g-Ig-cU$ has seven distinct zeros. It is $C^4$ by (3) and the smoothness on either side. Four applications of Rolle give at least three zeros of $A^{(4)}$. But off $y$,

$$
v^5 A^{(5)}(v)=C'-24y\,\mathbf1_{v>y}-120c v^5.
$$

If $c>0$ the right side is strictly decreasing, so $A^{(4)}$ increases then decreases, allowing also monotonicity throughout. It can have at most two zeros. The same holds at $c=0$ if neither constant branch vanishes. Otherwise $A^{(4)}$ is constant on one side and strictly monotone on the other. Three zeros force this constant to be zero. Repeating the argument for the lower derivatives using the zeros supplied by Rolle forces $A$ itself to vanish on that entire side and to be strictly monotone on the other. This contradicts the zeros at both endpoints.

Putting $y=p/(\rho^j X_0)$ gives the exact signed error

$$
L_x J=\sqrt{X_0}\sum_{j=0}^7 c_j
\sum_{\rho^j X_0<p<\rho^j X_0 v_5}a(p)\frac{\log p}p
R_x\left(\frac{p}{\rho^j X_0}\right).
\tag{4}
$$

Every inner sum has one sign. The coefficients alternate. The formula still counts correctly when the eight intervals overlap, since each occurrence has its own $j$.

For $s\ge2$ each of the eight intervals has logarithmic prime mass $\sum\log p\ll X_0/m$ by [the short elementary sieve estimate](CylinderMoments.md#a-short-elementary-sieve-estimate). Constant dilations and fixed $a_0,b$ only change the implicit constant. Hence

$$
|L_x J|\ll\sqrt{X_0}\,m^{-6}\ll m^{s/2-6}.
\tag{5}
$$

For $0<s<2$ counting integers gives $O(m^{-5}(X_0/m+1)\log(2X_0)/\sqrt{X_0})$, which is bounded. Since the six interpolation coefficients stay bounded, the sample estimate passes to all sufficiently large $X$ through $s=12$, including $N=0$. This proves Theorem 1.

## A positive window and its signed difference

Let $f(t)=F(e^t)$ and $\partial=d/dt$. One can see the shape without subtracting close floating point numbers. Put $k_a(v)=e^{a(\beta-v)}\mathbf1_{[0,\beta]}(v)$. Then

$$
B(u)=24\bigl(k_{-1}*k_{-1}*k_0*k_1*k_2*k_3\bigr)(u).
\tag{6}
$$

Indeed $f$ is $C^4$ by (3), its fourth derivative is locally absolutely continuous, and

$$
(\partial+1)^2(\partial-1)(\partial-2)(\partial-3)f(t)
=-24\mathbf1_{t>0}
$$

almost everywhere. The three positive roots kill the low branch, the repeated negative root kills $(A+Bt)e^{-t}$, and the constant term gives $4(-1)(-2)(-3)=-24$. Replace each of these five factors by

$$
g(t+\beta)-e^{a\beta}g(t)=\int_0^\beta k_a(v)(\partial-a)g(t+v)\,dv.
$$

After applying the remaining difference with $a=0$ and setting $t=-u$, the two indicators select precisely the slab $u-\beta<\sum_{i=1}^5 v_i\le u$ inside the five-dimensional box. The choice of endpoints has zero volume. This proves (6) for every $u$. In particular $B$ is positive exactly on $(0,6\beta)$ and has mass $\beta A$, where

$$
A=4(1-\rho^{-1})^2(\rho-1)(\rho^2-1)(\rho^3-1)>0.
$$

The signed weight $H$ is negative first, positive last and has exactly one interior zero. To see this, for increasing pairs $x_1<x_2$ and $y_1<y_2$ the two-by-two determinant of $k_a(x_i-y_j)$ is nonnegative. If both off-diagonal entries are positive then so are the diagonal entries and the products are equal. The property is preserved by convolution, since expanding the determinant for a convolution gives the integral over $v_1<v_2$ of the product of the two determinants at the intermediate pair. Thus $B(u-\beta)/B(u)$ is nondecreasing on the overlap. It cannot equal one throughout an interval. On $\ell\beta<u<(\ell+1)\beta$ the coefficient of $e^{-u}$ in $H$ is

$$
3\sum_{j=0}^{\ell}c_j\rho^j
=-3\rho^{\ell+1}[z^\ell]\frac{W_7(z)}{z-\rho}\ne0
\qquad (0\le\ell\le6).
$$

The quotient has only positive roots, so every coefficient is nonzero. The other functions $1,e^{-2u},e^{-3u},e^u,ue^u$ are linearly independent together with $e^{-u}$. Continuity and the strict signs off the overlap finish the proof.

### Folding the seven strips

For $0\le v\le\beta$ put $B_j=B(v+j\beta)$ and $H_j=H(v+j\beta)$. At every fixed phase,

$$
\sum_{j=0}^5 B_j=A,\qquad
\sum_{j=0}^6 H_j f_j=\sum_{j=0}^5 B_j(f_{j+1}-f_j).
\tag{7}
$$

For the first identity, in (6) integrate over the other five variables. The six translates of the $k_0$ factor tile the required range once almost everywhere. Equivalently, telescope the $T-1$ factor between the vanishing low expression and the constant high expression. For the second identity use $H_j=B_{j-1}-B_j$, with $B_{-1}=B_6=0$.

The Lean proof [telescopes the two identities](LiuSlicePhase.lean) and proves nonnegativity using ordinary derivatives. Set $D_a g(x)=xg'(x)-ag(x)$ and $\Delta_a=T-\rho^a$. The [four derivatives](LiuSliceRamp.lean) $D_3,D_2,D_1,D_{-1}$ applied in order to $-F$ give $g_4(x)=24\max(1-1/x,0)$ for $x>0$. Then $\Delta_{-1}g_4$ increases from zero to $24(1-\rho^{-1})$ on $[1/\rho,1]$ and is constant on each side. Thus $\Delta_0\Delta_{-1}g_4\ge0$. Since $D_a$ commutes with each $\Delta_b$ and $D_ag\ge0$ implies $\Delta_ag\ge0$ by [monotonicity of $x^{-a}g(x)$](LiuSliceFlux.lean), working backwards gives [nonnegative weights and bounds between the smallest and largest changes](LiuSliceConvex.lean).

Thus after dividing by $A$ the signed reading at that phase is a convex average of adjacent changes. Constant profiles disappear. The ramp $f_j=a+bj$ gives $b$ exactly. The normalization is independent of the phase and of $a$. At $\rho=16/15$ we have $A=22351/729000000$. For actual primes let $\mu_j$ put mass $a(p)\log p/p$ at $v=\log(p/X)-j\beta$ on the half-open strip $0\le v<\beta$. By linearity,

$$
\frac{D(X)}{A\sqrt X}=\sum_{j=0}^5\int_{[0,\beta)} \frac{B(v+j\beta)}A\,d(\mu_{j+1}-\mu_j)(v).
\tag{8}
$$

Any measure common to all seven strips cancels exactly, even if it is highly nonuniform in $v$. Different strips need not put mass at the same phases. That is where the arithmetic enters.

### Finite checks

Run [check_slice.py](check_slice.py) with Python 3.10 or later beside [check_moment_rows.py](check_moment_rows.py). It compares the principal form of discriminant $-23$ with the test $t^3-t-1\mid t^p-t$ over $\mathbb F_p$ for every prime $23<p\le24549$. Both give 444 primes. It also compares the differences with (6) at 73 arguments. At $\rho=16/15$ the signed sums in (1) have the following values. The columns count negative and positive prime contributions.

| $X$ | Negative | Positive | $D(X)$ rounded |
| ---: | ---: | ---: | ---: |
| 64 | 0 | 0 | 0 exactly |
| 729 | 6 | 4 | $-6.91657937\cdot10^{-6}$ |
| 4096 | 19 | 22 | $-7.95367553\cdot10^{-7}$ |
| 15625 | 63 | 86 | $-2.53649992\cdot10^{-7}$ |

The finite sums use rational enclosures of logarithms by range reduction and a geometric bound for the discarded series. The comparison to eight separately evaluated sums is a decimal diagnostic. In a separate test of (4), take $X_0=4096$, $s=6$, $m=3000$, $b=1$ and $x=(1+1/(2m))^6$. Of 41 split primes in the union of the windows, **four** change branch. They are $4993,4999$ at $j=3$ and $5659,5683$ at $j=5$. The entire correction to $J$ is approximately $-9.18271006\cdot10^{-14}$. This example uses $a_0=4096/3000^6$.

## Growth on split primes

**Theorem 2 (written).** For the identity of $W$ take the split indicator above a fixed admissible cutoff $K\ge23$. Write $\alpha$ for the supremum of $\Re\nu-1/2$ over the nontrivial zeros of $\zeta_W$. Fix any $a_0,s>0$ and any one fixed infinite progression. Use its indices $M\le m\le M(\log M)^{4/s}$, denoted by $S_M$. For either sign,

$$
\lim_{M\to\infty}\frac{\log(1+\max_{m\in S_M}(\pm D(a_0m^s))_+)}{\log M}
=\lim_{M\to\infty}\frac{\log(1+\sum_{m\in S_M}(\pm D(a_0m^s))_+/m)}{\log M}
=s\alpha .
\tag{9}
$$

The smaller of the two signs has the same limit for each statistic. There is no restriction $s\le12$ here. This second argument uses the split field's explicit formula. It requires no assumption about the location of the zeros.

Let $r=\rho^{-1}$, $c=\lambda\beta(1-r)$, and let $A_0(t)$ denote the centered split tent called $A(t)$ in [the two-interval proof](CylinderPair.md). With $\Phi$ as in [the two smooth identities](CylinderCell.md#two-identities-for-the-proof), set $h=\Phi*A_0$. Then

$$
h(t)=e^{t/2}\left([(T-1)(T-r)Z](e^t/\rho)-4c\right).
$$

For $S_\beta h(t)=h(t+\beta)$, the exact identity is

$$
D(e^t)=-\rho^{-1/2}\prod_{a\in\{-1,0,1,2,3\}}
(\rho^{-1/2}S_\beta-\rho^a)\,h(t+\beta).
$$

The extra factor at $a=0$ kills the constant inside the parentheses defining $h$. On a growing mode $e^{zt}$ of $A_0$ this multiplies the coefficient by

$$
-e^{(z-1/2)\beta}
\prod_{a\in\{-1,0,1,2,3\}}\left(e^{(z-1/2)\beta}-\rho^a\right)
\frac{24}{(1-w)(1+w)(2+w)(3+w)},\qquad w=\tfrac12-z .
$$

The rational factor is $\int\Phi(v)e^{-zv}dv$, obtained by integrating the two pieces. For $0<\Re z<1/2$ the modulus of $e^{(z-1/2)\beta}$ is strictly between $r$ and $1$. Every factor is nonzero. The multipliers stay bounded on the closed half-strip, and termwise convolution is justified by $\int|\Phi(v)|\max(1,e^{-v/2})\,dv<\infty$ and the absolute convergence in [the mode expansion](CylinderPair.md#the-modes). The bounded remainder remains bounded, the half-moment sum stays finite, and the distinct growing exponents are unchanged.

The [positive and isolating kernels](CylinderPair.md#a-positive-kernel-and-an-isolating-kernel) depend on those exponents. Their proof for [both signs on every progression](CylinderPair.md#from-both-signs-to-every-progression) therefore applies with these new coefficients and gives (9), including the bounded case $\alpha=0$. For **each fixed sign separately**, on dyadic half-open rows $[M,2M)$ the corresponding statement is a **limsup**. A smaller limsup for that sign would contradict (9) by covering a long row by $O(1+\log\log M)$ dyadic rows. The covering argument allows different short rows for the two signs. The claim about the smaller sign in (9) concerns the long rows.

In this field the [holomorphy argument and Liu's Theorem 12.2](CylinderPair.md#the-test) identify $\alpha=0$ with $C(T)=o(T)$. Hence it suffices to bound the smaller signed statistic in (9) by $M^\varepsilon$ at arbitrarily large starts for each $\varepsilon>0$. The preferred sign may change between starts.

**Open arithmetic question.** Can one prove that recurring bound directly for the split primes, or the all-late estimate in Theorem 1, using the adjacent changes in (8)? The exact cancellation of the common part supplies an identity. The remaining signed variation between the actual prime measures has yet to be bounded at that strength.
