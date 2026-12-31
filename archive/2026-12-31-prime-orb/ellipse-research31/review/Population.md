# Cancellation with the large single-prime count retained

Written consequence of [Balanced](Balanced.md), 31 December 2026. Use [Long](../../ellipse30/Long.md) for the long notation, and $b(n)$ only for the signed inverse coefficient. Put
\[
 k_z(n)=\#\{p>z:v_p(n)=1\},\qquad s_y(n)=\prod_{p\le y}p^{v_p(n)},
 \qquad D_c=\sum_{d\mid c}1/d.
\]
Here $z\ge23$ is arbitrary and may depend on the final scale. The cutoff $y$ can be chosen independently of $z$. Write $L=\log X$.

**Theorem.** For fixed $B>0$ there is a $\kappa_B>0$ such that, uniformly in $X\ge2$, $2\le y\le\exp(B L^{6/7})$, $c$ a positive integer, any complex table $H$ of modulus at most 1 and any $z\ge23$,
\[
 \left|\sum_{n\le X}b(n)H(k_z(n),s_y(n),n\bmod c)\right|
 \ll_B \sqrt{cD_c}\,X\exp(-\kappa_B L^{1/7}).
 \tag{1}
\]
Without the $k_z$ label one has the stronger exponent $1/6$ for $y\le\exp(B L^{5/6})$.

In particular this is simultaneous cancellation **within** each of the rational populations $k_z=2,4,\dots$, even if a label depends arbitrarily on the population and the complete small prime valuations. One may take $y=z=(\log X)^2$ at the long scale. A summed absolute statement follows by choosing the phase of the label separately in every cell. This does not mean separate absolute values can be put on all the individual terms within a cell.

## The marked coefficient and its logarithmic derivative

For $|\lambda|\le1$, let $g(n)=\lambda^{k_z(n)}b(n)$, using $0^0=1$. This is multiplicative and $|g|\le u$. Define $\Lambda_g=g^{*-1}*\partial g$, where $\partial g(n)=g(n)\log n$. This uses only the formal inverse at $g(1)=1$. Its support is on prime powers, by the product rule or the local expansion $Tg_p'(T)/g_p(T)$ with a factor $\log p$. The linear term is
\[
 \Lambda_g(p)=-\Lambda_1(p)\begin{cases}1&p\le z,\\ \lambda&p>z.\end{cases}
\]
This formula holds at 23. At $p\le z$ the exact identity is $\Lambda_g(p^j)=-\Lambda_1(p^j)$, of size at most $2\log p$. At $p>z$ the polynomial $g_p(T)=1-\lambda a(p)T+\varepsilon(p)T^2$ has inverse roots of modulus at most $1+\sqrt 2<3$, by $|a(p)|\le2$ and $|\varepsilon(p)|\le1$. Thus $|\Lambda_g(p^j)|\le2\cdot 3^j\log p$. For $T\ge2$ the total absolute contribution of powers $p^j\le T$, $j\ge2$ is $O(T^{9/10})$. Indeed there are at most $\sqrt T\log_2 T$ possibilities, and at the changed primes $p\ge29$ one has $3^j\le T^{\log 3/\log29}$ and $\log3/\log29<1/3$. This proves both
\[
 \sum_{n\le T}\frac{|\Lambda_g(n)|}n\ll\log T,\qquad
 \left|\sum_{n\le T}\Lambda_g(n)h(n)\right|
 \ll\sqrt{cD_c}\,T\exp(-\kappa_0(\log T)^{1/6})
 \tag{2}
\]
for a fixed $\kappa_0>0$, every $c$-periodic $|h|\le1$ and $T\ge2$. For the first, sum over dyadic intervals and use the elementary Chebyshev estimate at exponent one. For the second, use Balanced (1) first on primes by removing powers, then subtract the two prime prefixes split at $z$. The function $T\exp(-\kappa_0(\log T)^{1/6})$ is eventually increasing, and bounded arguments are absorbed by increasing the constant. This proof is uniform in $\lambda$ and in $z$, without any size relation between $z$ and $T$.

## A quantitative bootstrap

Write $F_h(X)=\sum_{n\le X}g(n)h(n)$, $A_c=\sqrt{cD_c}$. We claim
\[
 |F_h(X)|\le K A_c X\exp(-\gamma(\log X)^{1/7})
 \qquad(X\ge1)
 \tag{3}
\]
with $0<\gamma<\kappa_0$ fixed sufficiently small. Prove this by strong induction on the integer cutoff, simultaneously in all admissible parameters. The right side is eventually increasing, so for the induction one can also use all smaller real cutoffs by covering an initial compact interval with a fixed $K\ge1$. Since $\partial g=g*\Lambda_g$,
\[
 L F_h(X)=\int_1^X F_h(t)\,\frac{dt}t+\sum_{nd\le X}\Lambda_g(n)g(d)h(nd).
\]
For $t\ge\sqrt X$ the difference $L^{1/7}-(\log t)^{1/7}$ is at most $C L^{-6/7}\log(X/t)$ by the mean value theorem. Consequently the induction bound for the integral above $\sqrt X$ is at most
$K A_c e^{-\gamma L^{1/7}}\int_{\sqrt X}^X (X/t)^{1/2}dt$
for large $X$. The lower part is at most $K A_c\sqrt X$. Both cost $o(K A_c X L e^{-\gamma L^{1/7}})$.

Split the convolution at $T=\exp(L^{6/7})$. For $2\le n\le T$, use the induction bound at $X/n$ with weight $h(n\,\cdot)$. Since $L^{1/7}-(L-\log n)^{1/7}\le C$, the loss in the exponential is bounded. The first estimate of (2) gives a total at most
$O(K A_c X e^{-\gamma L^{1/7}}L^{6/7})$.
There is no $n=1$ term. For $n>T$, reverse the summation, using the second estimate of (2) on $T<n\le X/d$ with weight $h(d\,\cdot)$. Since $(\log T)^{1/6}=L^{1/7}$ and $\sum_{d\le X}|g(d)|/d\ll (1+L)^{2/3}$, this gives
$O(A_c X e^{-\kappa_0 L^{1/7}} (1+L)^{2/3})$.
All contributions together are smaller than the desired right side multiplied by $L$ for every sufficiently large $X$, uniformly for $K\ge1$. This closes (3).

## Joint small-prime labels

The following transfer works whenever a multiplicative $g$ satisfies the analogue of (3) for some fixed $0<\alpha<1$ in place of $1/7$, and $|g|\le u$ with the above local factors. For each residue $r$ let
\[
 V_r=\big[g(s)H_0(s,r)\mathbf1_{s\text{ supported on }p\le y}\big]
      *\big[g^{*-1}(s)\mathbf1_{s\text{ supported on }p\le y}\big].
\]
Then $(V_r*g)(n)=g(n)H_0(s_y(n),r)$ by splitting off the entire small-prime part. Arbitrary $|H_0|\le1$ is allowed. Majorize all $|V_r|$ simultaneously by $V$ obtained from absolute values of the two smooth factors.

For $\theta=1/(4\log(2y))$, one has
\[
 \sum_{d\ge1}V(d)d^{-1+\theta}\ll\log(2y)^C.
 \tag{4}
\]
Indeed the inverse local series at unmarked primes is $a_p$, bounded in absolute coefficients by $m_p$. Since $1-\theta>4/5$, its absolute sum at $p^{-1+\theta}$ is at most $(1-p^{-1+\theta})^{-2}=1+O(p^{-1+\theta})$. At marked primes $p\ge29$ the same bound in big-O form follows from $(1-3p^{-1+\theta})^{-2}$. The first factor of $V$ costs at most $(1+p^{-1+\theta})^2$. Finally $p^\theta\le e^{1/4}$ for $p\le y$, and $\sum_{p\le y}1/p\ll1+\log\log(2y)$ by dyadic subdivision and Chebyshev. This proves (4).

In the convolution take $r=n\bmod c$. For each divisor $d$ of the output index one applies (3) with the single periodic weight $k\mapsto V_{dk\bmod c}(d)$ divided by $V(d)$ when nonzero. For $d\le\sqrt X$, the resulting loss is at most
$O(K A_c X e^{-\gamma (L/2)^\alpha}\log(2y)^C)$.
For $d>\sqrt X$ use $\sum_{k\le X/d}|g(k)|\ll X/d$ and (4) to get
$O(X e^{-\theta L/2}\log(2y)^C)$.
Both are $O_B(K A_c X e^{-\gamma_B L^\alpha})$ for some $\gamma_B>0$ if $\log y\le B L^{1-\alpha}$. With $g=b$, Balanced (1) gives $\alpha=1/6$. For the marked $g$ use $\alpha=1/7$ and (3).

To restore the full table in (1) take $N=1+\lfloor\log_2 X\rfloor>k_z(n)$ for $n\le X$. Use the discrete Fourier expansion of $H(j,s,r)$ in $0\le j<N$. Each of its $N$ normalized Fourier coefficients is a function $H_0(s,r)$ bounded by 1. The marked estimates at the $N$th roots of unity apply to each term. The factor $N=O(1+L)$ is absorbed by decreasing $\kappa_B$. This proves (1).

## The actual signed long kernel

Take $Z$ large, $z=y=(\log Z)^2$, $K_1(x)=\sum_{n\ge1}a(n)\log n\, W(nx)$ for fixed smooth compactly supported $W$ inside $(0,1)$ as in Long. For $0<x\le1$,
\[
 |K_1(x)|+|xK_1'(x)|\ll_W x^{-1/2}\log(2/x).
\]
This follows by partial summation of the area estimate $\sum_{n\le t}a(n)=O(\sqrt t)$, once for $W$ and once for $uW'(u)$. No continuation of $F_1$ is required. For fixed $0<\delta<1$, Abel summation of (1) on $Z^{1-\delta}\le d\le Z$ gives
\[
 \left|\sum_{Z^{1-\delta}\le d\le Z} b(d)
 H(k_z(d),s_z(d),d\bmod c)\,K_1(d/Z)\right|
 \ll_{\delta,W} A_c Z e^{-\kappa_\delta(\log Z)^{1/7}} .
 \tag{5}
\]
Here $\int_0^1 x|K'_1(x)|\,dx$ and $\sup x|K_1(x)|$ are finite and the small prime condition holds uniformly at each prefix. The bound includes the endpoint when the lower cutoff is an integer, by taking a left limit of the prefix. Choosing $H$ supported on $k_z=2$ or on all $k_z\in\{4,6,\ldots\}$ is permitted. With $t(d)$ the number of turn primes occurring to exponent one, the exact relation $b(d)=(-1/2)^{t(d)}\mu_0(d)$ identifies the signed projection of the original mass table estimated here.

**Limitation.** This is a subexponential gain at scale $Z$. It is larger than $\sqrt Z b_{\rm scale}^{49}$ for fixed $J$ on the receiver shells as $b_{\rm scale}\to\infty$ even at $c=1$. The higher even populations in the mass row and their coupled difference at the required power remain unestimated by this argument. The proof uses the original $K_1$, not the modified higher-order kernels with possibly growing order. It is written mathematics only.

