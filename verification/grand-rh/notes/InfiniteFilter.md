# What an endpoint-preserving filter costs

[Multiplicative words](SquareLong.md) · [Prime energy](Energy.md) · [Branch and address costs](EightLimits.md)

I charge the energy of the accumulated product after each selected step and add those charges. Three choices matter. I can charge every factor or only completed blocks. I can prescribe the single endpoint value $F(1)=1$ or the entire product F. Finally I can permit infinite power series or require a finite polynomial at every step. Keeping the endpoint value alone permits small individual prices. A fixed degree cap still forces an infinite total.

## Exact normalization and two infinite filters

Let $z=e^{i\theta}$, $d\mu=d\theta/(2\pi)$, and $G=z-2$. The Cauchy kernel on the addresses $2^j$ gives
$$
 E(GF)=\int |GF|^2\frac{1-1/4}{|1-z/2|^2}\,d\mu
       =3\int |F|^2\,d\mu .
$$
Thus the initial bill is 3. Put
$$
 v=\sin(|\theta|/2),\quad w=\sqrt{1-z},\quad u=\Re w=\sqrt{v+v^2}
 \qquad(-\pi\le\theta\le\pi),
$$
taking the branch with $w(0)=1$ in the disk. Both $K=1-w$ and $H_\lambda=e^{-\lambda w}$, $\lambda>0$, have nonnegative absolutely summable coefficients and value one at 1. Indeed
$$
 K(z)=\sum_{j\ge1}\frac{\binom{2j}{j}}{4^j(2j-1)}z^j,\qquad
 H_\lambda=e^{-\lambda}\sum_{m\ge0}\lambda^m K^m/m!.
$$
These are probability generating functions. The exponential uses a Poisson number of K jumps. Neither filter has finite mean jump because its radial derivative tends to infinity as the radius increases to one.

For K, $1-|K|^2=2(u-v)$. By monotone convergence
$$
 \sum_{s\ge0} E(GK^s)
 =\frac32\int (1+\sqrt{1+1/v})\,d\mu=\frac92.
$$
Indeed the second average is $2\pi^{-1}\int_0^1 [v(1-v)]^{-1/2}dv=2$ after changing variables. Excluding the initial bill leaves $3/2$.

For the exponential, define the post-initial price
$$
 B(\lambda)=\sum_{s\ge1} E(GH_\lambda^s)
   =\frac3\pi\int_0^\pi \frac{d\theta}{e^{2\lambda u}-1}
   \le \frac{\pi}{2\lambda^2}.                                         \tag{1}
$$
I get this constant from the inequality $\sin x+\sin^2x\ge x$ for $0\le x\le\pi/2$. The derivative of the difference is
$2\sin(x/2)[2\cos(x/2)\cos x-\sin(x/2)]$, with one interior sign change from positive to negative, and both endpoint values of the difference are nonnegative. Hence $u\ge\sqrt{\theta/2}$ on the positive half. Extend the resulting majorant to infinity, substitute $t=\lambda\sqrt{2\theta}$, and use $\int_0^\infty t/(e^t-1)\,dt=\sum_{j\ge1}j^{-2}=\pi^2/6$. The same substitution and dominated convergence give
$$
 \lambda^2 B(\lambda)\to\pi/2\quad(\lambda\to\infty),\qquad
 \lambda B(\lambda)\to3/\sqrt2\quad(\lambda\downarrow0).
$$
For the second limit use
$\int u^{-1}d\mu=(2/\pi)\int_0^1 dv/[(1+v)\sqrt{v(1-v)}]=\sqrt2$
by $v=\sin^2 x$ followed by the tangent substitution. The large-$\lambda$ argument also gives $E(GH_\lambda^s)\sim3/(\pi\lambda^2s^2)$ as $s\to\infty$. For K the corresponding asymptotic is $3/(\pi s^2)$, since $|K|=\exp(-\mathop{\mathrm{arsinh}}\nolimits\sqrt v)$ and $\mathop{\mathrm{arsinh}}\nolimits\sqrt v\sim\sqrt{\theta/2}$ at zero, with a positive lower bound for its ratio to $\sqrt\theta$ on the rest of the positive half circle.

## What billing each microscopic prefix changes

Suppose a prescribed full block F is factored as $F_1\cdots F_k$, with $|F_i|\le1$ on the circle and $F_i(1)=1$. For L repeated blocks, the exact price when charging after every factor satisfies
$$
 \sum_{s=0}^{L-1}\sum_{j=1}^k E(GF^s F_1\cdots F_j)
 \ \ge\ k\sum_{s=1}^L E(GF^s).                                         \tag{2}
$$
The magnitudes decrease within each block. Equality is attained by using F first and identities thereafter. This is sharp when idle steps are allowed. For exponential factors with strictly positive parameters summing to a fixed $\lambda$, front-loading all but a vanishing fraction gives the same infimum, also for infinite L by dominated convergence with first step at least $\lambda/2$. This argument assumes contractivity and a fixed full endpoint F. Merely prescribing $F(1)=1$ supplies no positive lower bound on a single post-initial price when arbitrary degree is allowed.

For equal exponential steps $H_{\lambda/k}$, the infinite microscopic bill is $B(\lambda/k)\sim3k/(\sqrt2\lambda)$, while charging every kth step gives $B(\lambda)$. For fixed integer L the microscopic bill divided by k tends to
$$
 \frac{3}{2\lambda}\int\frac{1-e^{-2\lambda L u}}{u}\,d\mu .
$$
It is just a Riemann sum along the exponential path. The same limit holds for the elementary e-limit steps
$$
 F_p=1-pw=(1-p)+pK,\qquad p=\lambda/k\le1,\qquad F_p^k\to H_\lambda .
$$
Indeed the powers up to $Lk$ differ uniformly from the corresponding exponentials by $O_{\lambda,L}(k^{-1})$ by the Taylor expansion of the logarithm on a disk about 1. Over all steps one has exactly
$$
 \sum_{j\ge1} E(GF_p^j)=\frac{3}{2p}\int\frac{d\mu}{u-pv}-3
          \sim\frac{3k}{\sqrt2\lambda}.
$$
Here $v/u\le1/\sqrt2$, so the integrable domination is uniform. The price at block ends converges to $B(\lambda)$ even for infinitely many blocks. In fact $|F_p|^{2k}\le e^{-2\lambda(1-1/\sqrt2)u}$, giving an integrable geometric-sum majorant. All post-initial formulas omit the initial 3. The exponential limit saves no microscopic charges by itself.

## The unavoidable finite-word price

If a polynomial P has degree at most D and $P(1)=1$, then
$$
 E(GP)=3\sum_{j=0}^D |p_j|^2\ge 3/(D+1)
$$
with equality exactly for the uniform coefficients. For a prescribed sequence of degree caps $D_i$ on the factors, the total charge through step S is at least $\sum_{s=1}^S3/(1+\sum_{i\le s}D_i)$, without any sign or contractivity assumption. If one counts occupied addresses instead, the same single-prefix bound holds with the actual number of occupied addresses in the denominator. Multiplying by G adds at most one to the degree.

For probability coefficients every step of degree at most D has variance at most $D^2/4$, and independent jumps add their variances. If $X_s$ is the sum of the first s jumps, then
$$
 |\mathbb E e^{i\theta X_s}|^2
 =\mathbb E\cos(\theta(X_s-X_s'))\ge 1-\theta^2 sD^2/4
$$
using an independent copy. Integrating the positive part on $|\theta|\le2/(D\sqrt s)$, $D\ge1$, gives at least $4/(\pi D\sqrt s)$ in energy per step. Thus even changing the bounded-degree probability filter after every step costs at least order $\sqrt S/D$.

More sharply, for a fixed probability polynomial with at least two occupied indices P, let $\sigma^2$ be its jump variance and g the gcd of the differences of its occupied indices. There are exactly g points with $|P|=1$. At each, the squared modulus is $1-\sigma^2 t^2+O_P(t^4)$ in the local angle t. Gaussian scaling there and geometric decay elsewhere give
$$
 E(GP^s)\sim\frac{3g}{2\sqrt\pi\,\sigma\sqrt s},\qquad
 \sum_{s=1}^S E(GP^s)\sim\frac{3g\sqrt S}{\sqrt\pi\,\sigma}.
$$
A monomial pays 3 at every step. For arbitrary fixed complex polynomial coefficients the degree bound alone already precludes a finite infinite bill.

There is also a degree obstruction to reproducing the *individual* heavy-tail prices by a bounded-step construction through step S. A price of order $S^{-2}$ at step S requires $D\gg S^{3/2}$ under the probability assumption. The cumulative bill is a different objective.

### Sharp finite horizon if only the endpoint value is fixed

Among all sequences of S probability polynomials of degree at most D, each with value one at 1, the infimum of the total post-initial prefix price is
$$
 \left(\frac6{\sqrt\pi}+o(1)\right)\frac{\sqrt S}{D}
 \qquad(S,D\to\infty)
$$
along any joint path. To see the sharper lower bound, apply the variance inequality separately to each factor. The squared product on $|\theta|\le 2/D$ is at least $(1-D^2\theta^2/4)^s$. The integral in energy units is
$6(\pi D)^{-1}\int_0^1(1-t^2)^s dt\sim3/(\sqrt\pi D\sqrt s)$.
Sum in s. This argument is uniform in the filters and in D.

For the upper bound fix $0<\alpha<1/2$, $m=\lfloor\alpha D\rfloor$, and repeat
$$
 P_D(z)=\frac{1+z^{D-m}}{2}\frac{1+z+\cdots+z^m}{m+1}.
$$
Its scaled variance $\mathop{\mathrm{Var}}\nolimits(X)/D^2$ tends to
$v_\alpha=(1-\alpha)^2/4+\alpha^2/12$. On the scale $t=D\theta$ its squared magnitude tends uniformly on compact sets to
$\cos^2((1-\alpha)t/2)\mathop{\mathrm{sinc}}\nolimits^2(\alpha t/2)$, with $\mathop{\mathrm{sinc}}\nolimits(x)=\sin(x)/x$. Near zero the expansion is $1-v_Dt^2+O(t^4)$ uniformly since jumps divided by D lie in $[0,1]$, where $v_D=\mathop{\mathrm{Var}}\nolimits(X)/D^2$. Away from zero on fixed compact sets the limit is strictly below one. For $0<|t|\le\pi D$ the uniform factor has modulus at most $\pi D/((m+1)|t|)$. Thus beyond a large fixed cutoff one can reserve two powers for integrability and bound the rest geometrically. Gaussian scaling at zero now gives
$D\sqrt s\,E(GP_D^s)\to3/(2\sqrt{\pi v_\alpha})$
as $s,D\to\infty$. The finitely many initial s contribute $O_\alpha(1/D)$ apiece by the same tail bound. Summing and then sending $\alpha\downarrow0$ proves the assertion. It concerns the fixed endpoint **value** only. The construction varies with D and does not approximate the whole function K.

## A finite implementation preserving the low coefficients of K

Let X have generating function K. Use $X_D=\min(X,D)$ and let $K_D$ be its polynomial. This keeps all coefficients below D exactly, puts the remaining mass at D and gives $K_D(1)=1$. For $j\ge1$,
$$
 \Pr(X\ge j)=4^{1-j}\binom{2j-2}{j-1}\sim(\pi j)^{-1/2}
$$
by telescoping the coefficients and using Stirling's formula. Thus $\|K_D-K\|_\infty=O(D^{-1/2})$. The variance satisfies
$$
 \sigma_D^2=\mathop{\mathrm{Var}}\nolimits(X_D)\sim\frac4{3\sqrt\pi}D^{3/2}
$$
by summing $(2j-1)\Pr(X\ge j)$ up to D and subtracting the squared mean $O(D)$.

Here is the precise cumulative effect. For $S,D\to\infty$,
$$
 \boxed{\displaystyle
 \sum_{s=0}^S E(GK_D^s)=\frac92+
 \frac{3\sqrt3}{2\pi^{1/4}}\frac{\sqrt S}{D^{3/4}}
 +o\!\left(1+\frac{\sqrt S}{D^{3/4}}\right).}                            \tag{3}
$$
In particular convergence to $9/2$ holds exactly when $D/S^{2/3}\to\infty$. This threshold belongs to this truncation rule.

For the proof set $p_D(\theta)=|K_D(e^{i\theta})|^2$. On $1/D\le\theta\le\pi$ one has $1-p_D(\theta)\gg\sqrt\theta$ for large D. Indeed the independent-copy expression for $1-p_D$ includes the event that one jump is 1 and the other j has $1/4\le(j-1)\theta\le1/2$. For small $\theta$ there are order $1/\theta$ such indices below D and each mass is $\gg\theta^{3/2}$. Away from zero take just jumps 1 and 2. The resulting integrable majorant $C/\sqrt\theta$ on this region and pointwise convergence of the geometric sum give the full $9/2$ in the limit.

For $0\le\theta\le1/D$, the same difference expression and $1-\cos x\asymp x^2$ for $|x|\le1$ yield
$$
 1-p_D\asymp \sigma_D^2\theta^2,\qquad
 1-p_D=\sigma_D^2\theta^2(1+O(D^2\theta^2)).
$$
The integral of the sum on this region is $O(\sqrt S/\sigma_D)$ using $\min(S+1,C/(\sigma_D^2\theta^2))$. When $S/\sqrt D\to\infty$, put $t=\sigma_D\sqrt S\,\theta$. The upper limit tends to infinity. For fixed t the geometric sum divided by S tends to $(1-e^{-t^2})/t^2$ with the continuous value at zero. The bound $C\min(1,t^{-2})$ permits integration. Since the integral from zero to infinity is $\sqrt\pi$ by parts, the small region contributes
$$
 (1+o(1))\,3\sqrt S/(\sqrt\pi\,\sigma_D).
$$
If $S/\sqrt D$ stays bounded this region and the proposed correction both vanish. Applying these alternatives on subsequences proves (3) along arbitrary joint paths. In particular a degree comparable to $S^{2/3}$ leaves a nonzero extra bill. Matching an individual late price $E(GK_D^S)=O(S^{-2})$ instead requires $D\gg S^2$ for this truncation, since the same low-angle bound gives a contribution $\gg1/(\sigma_D\sqrt S)$ if $S/\sqrt D\to\infty$. Conversely $D\ge c S^2$ suffices by bounding the small interval by $1/D$ and using $p_D^S\le e^{-c' S\sqrt\theta}$ elsewhere.

A fully polynomial e-limit block is $((1-\lambda/k)+(\lambda/k)K_D)^k$ for $k\ge\lambda$. Its uniform error against $H_\lambda$ is $O_\lambda(k^{-1}+D^{-1/2})$ by the preceding logarithm argument and telescoping the k contractive factors. After L blocks the degree is at most $LkD$, so the largest possible dyadic address in the product with G is $2^{1+LkD}$. For fixed L this proves finite approximation of all block-end prices, and of microscopic totals divided by k, as both parameters grow. For fixed finite k and D the infinite bill diverges by the degree obstruction. The limits in horizon and polynomial approximation cannot simply be exchanged.

## Actual atoms and the endpoint exception

For a fixed finite arithmetic sum $A(t)=\sum_m a_m m^{-it}$ with distinct positive integer m, set $z=2^{-it}$ and integrate against $dt/(\pi(1+t^2))$. This is the same convention as [the prime transform](Energy.md). Folding at period $2\pi/\log2$ gives
$$
 \|A G F\|^2=\int |F(e^{i\theta})|^2 B_A(\theta)\,d\mu,\qquad
 B_A(\theta)=\frac{2|G(e^{i\theta})|^2}{\log2}
 \sum_{k\in\mathbb Z}\frac{|A(t_k)|^2}{1+t_k^2},
 \quad t_k=(2\pi k-\theta)/\log2 .
$$
The series is uniformly convergent, so the weight is continuous. For $A=1$ this is the constant 3. At zero the values $A(t_k)$ are the exponential sums with coefficients $b_o=\sum_{j\ge0} a_{2^jo}$ grouped by odd part o. Distinct odd parts have distinct phases $e^{-2\pi i\log_2 o}$, since a dyadic ratio of odd integers must be one. By the finite Vandermonde identity,
$$
 B_A(0)>0\quad\Longleftrightarrow\quad b_o\ne0\ \text{for at least one odd part}.
$$
In particular every nonzero finite **prime-only** input has positive endpoint weight, even if $A(0)=0$. For prime powers one must test the grouped condition.

Boundedness of the folded weight gives summability for K and $H_\lambda$. With a positive endpoint weight their single-step asymptotics above acquire the factor $B_A(0)/3$, by dominated convergence on the rescaled angle. Under this same positive endpoint condition, every fixed finite probability filter with value 1 at 1 has divergent total by the near-zero variance lower bound. More generally, even a fixed complex polynomial P with that endpoint gives divergence, since $|P(e^{i\theta})|\ge1-C|\theta|$ near zero gives at least order $1/s$ in the sth bill. If every odd-part sum vanishes, then $A(t)=(1-z)A_1(t)$ by polynomial division in each fiber, so $B_A(\theta)=O(\theta^2)$ near zero. The finite filter $(1+z)/2$ then has finite total because $1-|P|^2=\sin^2(\theta/2)$. These checks concern multiplication by translated copies of **a fixed input**. They do not identify a changing prime window with successive filter powers or give an RH estimate.

## Reproducing the numerical integrals

Midpoint quadrature at 200,000 equal subintervals after $\theta=\pi t^2$, $0<t<1$, gave $1.41421356237$ for the mean of $1/u$ and $4.499999999996$ for the K total. The post-initial B values at $\lambda=1,2,10$ were approximately $1.081483745,0.328398244,0.015434417$. For $\lambda=1$, the elementary microscopic total divided by k at $k=10,100,1000$ was $1.92245617,2.10092299,2.11927580$, approaching $3/\sqrt2$. These are floating-point checks. The proofs above do not depend on them.

The following Python code uses midpoint samples and the symmetry of the circle. I use the positive real variable t only as a quadrature parameter here.

~~~python
from math import expm1, fsum, pi, sin, sqrt
n = 200_000
nodes = []
for j in range(n):
    t = (j + 0.5) / n
    v = sin(pi*t*t/2)
    nodes.append((2*t/n, sqrt(v+v*v), v))

def average(f):
    return fsum(weight * f(u, v) for weight, u, v in nodes)

print(average(lambda u, v: 1/u))
print(1.5 * average(lambda u, v: 1 + sqrt(1 + 1/v)))
for lam in (1, 2, 10):
    print(3 * average(lambda u, v: 1/expm1(2*lam*u)))
for k in (10, 100, 1000):
    print(1.5 * average(lambda u, v: 1/(u-v/k)) - 3/k)
~~~

For the corresponding finite real coefficient identity, [RecursiveBudget.lean](../RecursiveBudget.lean) proves the whitening calculation. The limits of analytic filters and the arithmetic folding argument here are separate written proofs.
