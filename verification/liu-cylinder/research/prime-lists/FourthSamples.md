# The signed mean on the fourth powers

I wanted to know whether the arithmetic in [the fourth-power test](Triangle.md) still sees what I painted on the continuous cylinder. It does. The same sample values give me a signed mean I can evaluate and a second mean that preserves the growing oscillations. I have not obtained an upper bound for the second mean.

## Two measurements on the same sequence

For the splitting field of $X^3-X-1$ let $\mathcal P$ consist of the unramified, completely split primes. Write

$$
A(X)=\sum_{p\in\mathcal P}(X-p)_+\log p,\qquad
D(x)=e^{-3x/2}A(e^x)-e^{x/2}/12,\qquad d_n=D(4\log n).
$$

Use the probability densities $g$ and $w$ in [the positive average](PositiveAverage.md) and [the shifted paint](Paint.md). For either density I obtain

$$
\boxed{\quad \sum_{n\ge1}\frac4n f(t-4\log n)d_n
=(f*D)(t)+o(1)\qquad(t\longrightarrow\infty).\quad} \tag{1}
$$

The proof works for every twice continuously differentiable $f$ whose first two derivatives and value are bounded in absolute value by $C\exp(-c e^{|v|/2})$ for some $c,C>0$. The density convolutions give this bound, also after multiplication by $\cosh(v/2)-1$ if $c$ is decreased. The series is absolutely convergent for fixed $t$.

In particular,

$$
\boxed{\lim_{t\to\infty}\sum_{n\ge1}\frac4n g(t-4\log n)d_n=-\frac49.} \tag{2}
$$

This gives $\liminf d_n\le-4/9$. More locally, some $n$ with $|4\log n-t|\le 2\log t+O(1)$ has $d_n\le-4/9+o(1)$. Liu's estimate would follow from $d_n<-1/6$ **for all sufficiently large $n$**. The direction of the quantifier is the gap.

## Fractional fourth roots at the split primes

I first verify the cancellation used to pass from a continuous measurement to the samples. Write $e(u)=\exp(2\pi i u)$. For each fixed nonzero integer $h$, uniformly in $X\le Y\le 2X$,

$$
\sum_{\substack{X<p\le Y\\p\in\mathcal P}}\log p\,e(hp^{1/4})
\ll_{h,\epsilon}X^{11/12+\epsilon}. \tag{3}
$$

Here is an argument specific to discriminant $-23$. Apply the convolution below to each of $\zeta$, $L(s,\chi_{-23})$ and the standard Artin factor. Denote the coefficients of $L,1/L,-L'/L$ by $a,\mu,\Lambda$, respectively. From the Euler factors $|a|,|\mu|\le \tau$ and $|\Lambda(n)|\le 2\log n$ on prime powers, zero elsewhere. On the trivial factor $a(n)=1$. The quadratic character has bounded partial sums. For the standard factor the classical weight-one identity gives

$$
\sum_{n\ge1}a(n)q^n=\eta(z)\eta(23z)
=q\prod_{k\ge1}(1-q^k)(1-q^{23k}),\qquad q=e(z).
$$

See the [factor identification](PositiveAverage.md) and [Euler's pentagonal identity](https://dlmf.nist.gov/27.14). The partial sum through $Z$ is an alternating double sum over $1+r(3r-1)/2+23s(3s-1)/2\le Z$. There are $O(\sqrt Z)$ possible integers $s$. For fixed $s$ the integers $r$ form an interval and their alternating sum has absolute value at most one. Thus the partial sum is $O(\sqrt Z)$.

Let $U=V=X^{1/6}$. Since $\mu*a$ is the convolution identity and $a\log=a*\Lambda$, one has the exact decomposition

$$
\Lambda=\mu_{\le U}*(a\log)-\mu_{\le U}*a*\Lambda_{\le V}
+\Lambda_{\le V}+(\mu_{>U}*a)*\Lambda_{>V}.
$$

The third term vanishes on the interval. In the first two, group the short factors into $m\le X^{1/3}$ with coefficients $O_\epsilon(X^\epsilon)$, leaving $a(\ell)$ with an optional logarithm. Partial summation on $X/m<\ell\le Y/m$ costs
$O_{h,\epsilon}(X^\epsilon (X/m)^{1/2}X^{1/4})$ for the two nontrivial factors. In the trivial case extract the integral, of size $O_{h,\epsilon}(X^\epsilon (X/m)X^{-1/4})$ by one integration by parts, and bound the sum-integral error by total variation. Summing in $m$ costs $O_{h,\epsilon}(X^{11/12+\epsilon})$.

For the last term take dyadic lengths $M\ge N\gg X^{1/6}$, $MN\asymp X$, renaming the factors if necessary. Both coefficient sequences are $O_\epsilon(X^\epsilon)$. Cauchy in the longer variable leaves intervals in $m$ and phases $hm^{1/4}(n^{1/4}-{n'}^{1/4})$. For $n\ne n'$ the absolute derivative is monotone, comparable to $|h|X^{1/4}|n-n'|/(MN)$ and less than $1/2$ for large $X$. The [first derivative estimate](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf#page=1) bounds each inner sum by $O_h(MN X^{-1/4}/|n-n'|)$. The diagonal costs $O(MN)$ before the outer Cauchy factor. Summing the harmonic progression, the squared bilinear sum is

$$
O_{h,\epsilon}\!\left(X^{2+\epsilon}(N^{-1}+X^{-1/4})\right).
$$

The dyadic losses are absorbed into $\epsilon$. Combine the three estimates with weights $(1,1,2)/6$, which select the identity class on unramified primes. Prime powers of exponent at least two and the exceptional prime contribute $O(X^{1/2}\log^2 X)$. This proves (3).

Ordinary fixed-field Chebotarev supplies the zero frequency with density $1/6$. By trigonometric approximation and partial summation, for every continuous periodic $\phi$ of period one,

$$
\lim_{t\to\infty}\sum_{p\in\mathcal P}\frac{\log p}{p}
 f(t-\log p)\phi(p^{1/4})
=\frac16\int_{\mathbb R} f(v)\,dv\int_0^1\phi(u)\,du. \tag{4}
$$

Indeed, first restrict to a bounded range in $t-\log p$, where only a bounded number of dyadic intervals occur. For the tails, the sum of $\log p/p$ in any dyadic interval is bounded by the ordinary Chebyshev estimate. This makes the error uniform in $t$.

## Why the chord errors cancel

Put $H(X)=A(X)-X^2/12$ and $W_t(X)=X^{-5/2}f(t-\log X)$. The integral of $W_t H$ over $X>0$ equals $(f*D)(t)$. The part on $(0,1)$ tends to zero. Replace $H$ on $[a,b]=[n^4,(n+1)^4]$ by its linear interpolant and put $\Delta=b-a$.

For a prime in that interval the integral of the chord minus $(X-p)_+$ is exactly $(p-a)(b-p)/2$. For $X^2/12$ the excess is $\Delta^3/72$. The quadratic is subtracted in $H$. Write $\phi(u)=\{u\}(1-\{u\})$. Since $\Delta=4p^{3/4}(1+O(p^{-1/4}))$ and $(p-a)/\Delta=\{p^{1/4}\}+O(p^{-1/4})$, the weighted prime excess is

$$
8\sum_{p\in\mathcal P}\frac{\log p}{p}f(t-\log p)\phi(p^{1/4})+o(1)
\longrightarrow\frac29\int f.
$$

The coefficient is $8(1/6)(1/6)$ by (4). The weighted quadratic excess is

$$
\sum_{n\ge1} \frac{\Delta^3}{72}W_t(n^4)+o(1)
=\frac89\sum_{n\ge1}\frac1n f(t-4\log n)+o(1)
\longrightarrow\frac29\int f.
$$

In both replacements the error per dyadic shell in $X$ is bounded by a constant times $X^{-1/4}$ times the supremum of $|f|+|f'|$ over the corresponding translated range enlarged by $3$. This follows by differentiating $W_t$ and using $\sum_{p\le X}\log p\ll X$. The sum tends to zero by dominated convergence. The last limit is the ordinary logarithmic Riemann sum, using $4\log(1+1/n)=4/n+O(n^{-2})$.

It remains to read the interpolant at its vertices. For the triangular hat at $n^4$, set $h_+= (n+1)^4-n^4$ and $h_-=n^4-(n-1)^4$. Its integral is $(h_++h_-)/2=4n^3+4n$, its first moment about $n^4$ is $(h_+^2-h_-^2)/6=O(n^5)$ and its second absolute moment is $O(n^9)$. For $n\ge2$, Taylor expansion therefore gives

$$
n^6\int W_t(X)\,\mathrm{hat}_n(X)\,dX
=\frac4n f(t-4\log n)+O(n^{-3}L(t-4\log n)),
$$

where $L(u)=\sup_{|v-u|\le3}(|f(v)|+|f'(v)|+|f''(v)|)$. At $n=2$ the far endpoint is within $4\log 2<3$. The boundary hat at $n=1$ is negligible. Chebotarev gives $A(X)=X^2/12+o(X^2)$, so $d_n=o(n^2)$. Grouping $n$ by intervals of length one in $4\log n$ bounds $\sum n^{-1}L(t-4\log n)$ uniformly. The total error tends to zero. This proves (1).

## The mean and its limitation

Let $q(v)=\mathbf1_{v\ge0}(e^{-v/2}-e^{-3v/2})$. Its integral is $4/3$ and convolution with $e^{x/2}$ gives $\frac12e^{x/2}$. In the notation of the [all-prime calculation](PositiveAverage.md), the identity channel smoothed with $g$ has centered forward reading tending to zero. Indeed the excess is $T_2g/2$ in the two-sided formula, which tends to zero by Riemann–Lebesgue, since the multiplier times the Fourier transform of $g$ is integrable. The reversed train and the reversed main term tend to zero. These centered readings are bounded also toward $-\infty$.

Now remove the powers. Exponents at least three have finite total weight $\sum_{p,j\ge3}\log p/p^{j/2}$, so their smoothed contribution tends to zero. The exceptional prime can be included in the same way using all exponents. At the squares, $g_p^2=1$ for four of the six group elements. Chebotarev and partial summation give

$$
\sum_{\substack{p\ne23\\g_p^2=1}}\frac{\log p}{p}g(x-2\log p)
\longrightarrow \frac{4}{6}\frac12\int g=\frac13.
$$

The forward first-prime excess smoothed by $g$ thus tends to $-1/3$ and is bounded. Convolving it with $q$ gives $g*D$, hence the limit $-4/9$. All exchanges can first be made on the nonnegative trains and their positive main terms separately. This proves (2). The sample weights have mass tending to one. Since $|d_n|\ll n^2$, the tails beyond $|4\log n-t|>2\log t+c_0$ contribute $o(1)$ for a sufficiently large constant $c_0$, by double-exponential decay. Taking the least value inside the remaining interval proves the local assertion.

For $w$, a zero $\rho=1/2+z$ with $\Re z>0$ and multiplicity $m$ contributes a pole with residue

$$
-\frac{mW(z)}{6(z+1/2)(z+3/2)}\ne0.
$$

Indeed, multiply the bilateral transform of $D$ on its positive half-line by $W$ and use the [triangle transform](Triangle.md). More precisely take $D\mathbf1_{[0,\infty)}$ first. Restricting its smoothed output back to $t\ge0$ subtracts a superexponentially decreasing negative tail. The omitted negative input gives a superexponentially decreasing positive tail. The resulting two corrections are entire. The $o(1)$ discrepancy in (1) has Laplace transform holomorphic on $\Re z>0$. Thus the **sampled** $w$ mean retains the residue too. An eventual one-sided constant bound for this mean would exclude the growing modes by the same real-singularity argument as in the triangle note. Establishing such a bound independently remains open.

*Status.* Written derivation. The finite certificate linked in [Triangle.md](Triangle.md) checks a different assertion. Neither that computation nor the formal results on integer polynomials prove this asymptotic quadrature argument.
