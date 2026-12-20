# Recovering a prime window from two ellipse counts on composites

Fix $\rho=16/15$, $\beta=\log\rho$ and $R=\rho^8<2$. A prime in $(X,RX)$ may be too large for a table ending at $X$. Every **prime factor of a composite** in the same interval is smaller than $X$. We use this distinction to ask how much of the split-prime reading one can recover from the earlier table.

The answer below has bounded additive error for every sufficiently large real $X$. It gives a new sum to estimate. Its bound over arbitrarily late windows is still open.

## The second difference

Use $B,H$ and $D$ from [the seven-strip calculation](CylinderSlice.md#a-finite-sum), with the indicator of complete splitting of $x^3-x-1$ and $X>23$. Put

$$
\begin{aligned}
 J(u)&=H(u-\beta)-H(u)=B(u-2\beta)-2B(u-\beta)+B(u),\\
 D_J(X)&=\sqrt X\sum_{\substack{X<p<RX\\p\ \mathrm{split}}}
       \frac{\log p}{p}J(\log(p/X))
       =\rho^{-1/2}D(\rho X)-D(X).
\end{aligned}
$$

The factor $\rho^{-1/2}$ accounts for the change in normalization. The support of $J$ lies in $[0,8\beta]$ and both endpoints have value zero. Translating the three integrals shows that $\int J(u)\,du=\int uJ(u)\,du=0$. The two cancellations will remove the main term of each ellipse sum, even when the logarithm varies within the annulus.

[The second-difference proof](LiuSliceSecond.lean) checks the support and the equivalence of the continuous polylogarithmic budgets with explicit series and tail hypotheses. In particular, the extra difference preserves the **continuous** comparison. The calculation below does not require an interpolation claim from sparse samples.

## Two multiplicative functions

Let $r_0(n)$ and $r_1(n)$ count all integer pairs, with signs, for

$$
 Q_0(x,y)=x^2+xy+6y^2,\qquad Q_1(x,y)=2x^2+xy+3y^2.
$$

For positive integers set

$$
 A=\frac{r_0+2r_1}{2},\qquad C=\frac{r_0-r_1}{2}.
$$

Both functions are multiplicative. Write $U_F$ for the inverse of $F$ under Dirichlet convolution, for $F=A,C$. At a prime put $\chi(p)=A(p)-1$ and extend completely multiplicatively. The local rule is

$$
 U_F(p)=-F(p),\qquad U_F(p^2)=\chi(p),\qquad U_F(p^j)=0\quad(j\ge3).
$$

Indeed $F(p^{j+2})=F(p)F(p^{j+1})-\chi(p)F(p^j)$. At $23$ both functions take the value one on every power and $\chi(23)=0$. The proofs of [multiplicativity](EllipseProduct.lean) and [inversion](EllipseInverse.lean) use the original lattice counts.

For $dk=n$ define

$$
 Q(d,k)=U_A(d)A(k)+2U_C(d)C(k).
$$

If $d$ contains a prime cube then $Q(d,k)=0$. Otherwise write $d=bz^2$ with $b,z$ coprime and squarefree. Expansion cancels both cross terms and gives

$$
 Q(d,k)=\frac34\mu(b)\chi(z)
       \bigl(r_0(b)r_0(k)+2r_1(b)r_1(k)\bigr).
\tag{1}
$$

Thus the calculation pairs the first ellipse with itself and the second with itself. The relative factor two survives.

## What the square-zero coefficient does

Use $w^2=0$ and attach $1+w\log k$ to the second factor $F(k)$. This preserves multiplicativity because $(1+w\log a)(1+w\log b)=1+w\log(ab)$. The convolution with the unpainted $U_F$ now has coefficients

$$
 (U_F*F)(n)+w\sum_{dk=n}U_F(d)F(k)\log k.
$$

The constant coefficient vanishes at every $n>1$. If $n=ab$ with $a,b>1$ coprime, the two factors at $a,b$ therefore have product zero. In particular the signed logarithmic coefficient vanishes. Subtracting any function of $n$ from $\log k$ changes nothing in this **full** divisor sum. The two pieces of a cut sum can each change.

[Lean checks the product and both cancellations](EllipseLogPaint.lean) for multiplicative functions with $U_F*F=1$. For instance, $n=59\cdot 2$ admits the coprime decomposition, while $n=59^2$ has no such decomposition. This is why the powers must be treated separately.

## An exact cut followed by an estimate

Write $L=\lfloor X^{5/6}\rfloor$, and let $\theta$ be either $5/6$ or $1$. Define

$$
 e_n(d,k)=Q(d,k)\bigl(\log k-(1-\theta)\log n\bigr),
 \qquad f_X(n)=\frac{\sqrt X}{n}J(\log(n/X)).
$$

Every outer sum in this section is over $X<n<RX$. Let $\omega(n)$ count the distinct prime factors. Set

$$
\begin{aligned}
 E_\theta &=\sum_n f_X(n)\sum_{dk=n,\ d\le L}e_n(d,k),\\
 P_\theta &=\sum_{n=p^j,\ j\ge2} f_X(n)\sum_{dk=n,\ d\le L}e_n(d,k),\\
 S_\theta &=\sum_{\omega(n)\ge2} f_X(n)\sum_{dk=n,\ d>L}e_n(d,k).
\end{aligned}
$$

Then

$$
 \boxed{6\theta D_J(X)=S_\theta+E_\theta-P_\theta.}
\tag{2}
$$

For $\omega(n)\ge2$ the full sum is zero. For higher prime powers the low parts in $E_\theta$ and $P_\theta$ cancel. At a prime only $(1,p)$ occurs in the low part. Its coefficient is $\theta(A(p)+2C(p))\log p=3\theta r_0(p)\log p/2$. The [splitting law](FullTurn.md) gives $r_0(p)=4$ at a split prime and zero at every other prime above 23. These three cases prove (2).

[The finite identity in Lean](EllipseComposite.lean) holds for any real $\theta$, any positive integer $L$ and any finite weighted set of integers above $L$. It uses $r_0(p)/4$ for the prime reading. The choice of $J$ and the estimates below are separate.

**Proposition.** As $X$ tends to infinity,

$$
 5D_J(X)=S_{5/6}+O(1),\qquad 6D_J(X)=S_1+O(1+\log X).
\tag{3}
$$

Every prime factor needed for $S_\theta$ is less than $X$. In each surviving term $k<R X^{1/6}$, since $d>L$. For $\theta=1$ the term $k=1$ vanishes, so even $d<X$. One can compute the larger factors in (1) from the local prime data. No primality information about new primes inside the band is needed to form $S_\theta$.

### Prime powers

For $n=p^j$, at most three terms survive. The local recurrence, or the six cases of the cylinder, gives $|F(p^j)|\le j+1$, including the prime $23$. The absolute contribution to $P_\theta$ is at most a constant times

$$
 X^{-1/2}\sum_{2\le j\le \log(RX)/\log 2}
       j(j+1)\sum_{p\le(RX)^{1/j}}\log p.
$$

The elementary Chebyshev estimate bounds the term $j=2$ by a constant. The other terms give $O(X^{-1/6}(1+\log X)^3)$. Thus $P_\theta=O(1)$.

### The two plane sums

Let $K$ stand for $J$ or $uJ(u)$. For either $F=A,C$ and $Y\ge1$,

$$
 \sum_{k\ge1}\frac{F(k)}{k}K(\log(k/Y))=O(Y^{-3}).
\tag{4}
$$

To see this, take one form $Q_i$ and put $h=Y^{-1/2}$. Its sum is $h^2\sum_{v\in\mathbb Z^2}\phi(hv)$, with $\phi(x)=K(\log Q_i(x))/Q_i(x)$ on the annulus $1\le Q_i(x)\le R$ and zero elsewhere. The determinant of either quadratic form is $23/4$. A linear change of variables followed by polar coordinates gives

$$
 \int_{\mathbb R^2}\phi(x)\,dx=\frac{2\pi}{\sqrt{23}}\int_{\mathbb R} K(u)\,du=0.
$$

Here is the error estimate. In one real variable a compactly supported $C^4$ function $f$ with piecewise smooth fifth derivative of bounded variation satisfies

$$
 \left|h\sum_{j\in\mathbb Z} f(hj)-\int f\right|
 \le C h^6\,\operatorname{Var}(f^{(5)}).
$$

Indeed the periodic Bernoulli function of order six divided by $6!$, rescaled by $h^6$, is a bounded sixth primitive of the difference between Lebesgue measure and the weighted lattice comb, up to sign. Integrate against the finite measure $d f^{(5)}$. This includes the jumps of $f^{(5)}$.

For $\phi$ the bound is uniform in every horizontal and vertical section. The two branches of the function called $F(y)$ in [the window definition](CylinderSlice.md) agree through order four at $1$. Every knot lies on one of finitely many fixed ellipses. A line meets each in at most two points. The section lengths and all one-sided derivatives through order six are bounded uniformly on those pieces since $Q_i\ge1$ wherever the profile is active. Apply the one-variable bound on each horizontal row, of which $O(1/h)$ meet the support. Multiply their errors by $h$, then apply the vertical bound at each real horizontal coordinate and integrate over the fixed horizontal support. The resulting error is $O(h^6)$, proving (4).

### Putting the cutoff in the logarithm

With $Y=X/d$ and $u=\log(k/Y)$ the logarithmic weight is exactly

$$
 \log k-(1-\theta)\log n=\log(X^\theta/d)+\theta u.
$$

Also $\sum_{d\le y}|U_F(d)|\ll y$. In fact $|U_F(bz^2)|\le A(b)$ by the prime rules, and counting lattice points gives $\sum_{b\le t}A(b)\ll t$ for $t\ge1$. Sum $y/z^2$ over $z\le\sqrt y$.

For each $F=A,C$ the corresponding contribution to $E_\theta$, before its multiplier of one or two, is

$
 \sqrt X\sum_{d\le L}\frac{U_F(d)}{d}\sum_{k\ge1}\frac{F(k)}k
       \bigl(\log(X^\theta/d)+\theta u\bigr)J(u).
$

By (4), the band $L/2^{j+1}<d\le L/2^j$ in $E_\theta$ contributes at most

$$
 C\sqrt X (L/X)^3 2^{-3j}
       \bigl(1+j+|\log(X^\theta/L)|\bigr).
$$

The factor $\sqrt X (L/X)^3$ is bounded. At $\theta=5/6$ the logarithm is bounded too. At $\theta=1$ it is $O(1+\log X)$. Sum the geometric series and use (2) to obtain (3).

## A check on the sign of the square correction

At an unramified prime let $g$ be the cylinder class, $\epsilon(g)$ its parity and $a(g)=1-\delta\mathbf1_{g=e}$. Write $b(n)=1-\delta r_0(n)/4$. [Lean checks](EllipseSquareWeight.lean)

$$
 r_0(p^2)=r_0(p)+2,\qquad
 b(p^2)=a(g^2)-\frac{\delta}{2}\epsilon(g)=b(p)-\frac{\delta}{2}.
$$

For $59$ the count changes from four to six. For $5$ and $13$ it changes from zero to two, even though the squares of their two group elements belong to different classes. The parity correction reconciles those readings. At $23$ both counts are two. The average of the corrected weight over the six **group elements** is $1-2\delta/3$. This finite average alone provides no error term for an average over actual primes.

## Reproduction and remaining question

Run [check_composite.py](check_composite.py) beside [check_slice.py](check_slice.py) and [check_moment_rows.py](check_moment_rows.py) with Python 3.10 or later. The first pass forms the mixed sums using only factors below $X$. The second enumerates both full ellipses independently and compares splitting with the cubic. The identities are checked coefficient by coefficient in the basis $\log p$ before numerical evaluation. Rational enclosures for the recovered and direct readings overlap and their combined width is below $10^{-32}$ in all eight comparisons.

| $X$ | Split primes in the band | Integers with $\omega(n)\ge2$ | $D_J(X)$, rounded |
| ---: | ---: | ---: | ---: |
| 64 | 1 | 32 | $5.9557702\cdot 10^{-8}$ |
| 729 | 13 | 419 | $7.6229755\cdot 10^{-6}$ |
| 4,096 | 49 | 2,442 | $9.9033845\cdot 10^{-7}$ |
| 15,625 | 178 | 9,491 | $4.4288703\cdot 10^{-6}$ |

By (3) a polylogarithmic bound for $S_{5/6}$ would give the same bound for $D_J$. The outstanding arithmetic problem is to bound this signed sum over all sufficiently late windows. The full cancellation at each mixed integer explains the change of variables. It does not control the size of either side of the cut.
