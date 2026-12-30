# Nested prime cylinders

[The Δ kernel](Tower.md) · [Moving windows](Energy.md) · [Family scores](JointFamily.md)

## What nesting buys us

I keep every earlier prefix when I enlarge the cylinder. A new layer inherits the signed running sum. Only after adding the next contributions do we square its magnitude. This leaves room for cancellation across a seam. The energy recorded behind that seam stays in the total.

Here is a single infinite, nonnegative series that tests **all standard L-functions of unitary cuspidal representations of all positive ranks over number fields**. It uses one finite collection of functions and finitely many prime powers at each depth. For the positive symmetric powers of Δ a second version uses only rational primes and the original two-variable kernel. The convergence of either series is an open arithmetic question here.

I give written proofs here. The separate Lean theorems for [ζ](../Disk.lean) and [Dirichlet characters](../Characters.lean) prove equivalences using Taylor coefficients. Here I use a running sum over prime powers instead.

## 1. The construction

Fix one member $\pi$ and work in the normalization centered at $1/2$. The degree over the rationals is $D=d[K:\mathbb Q]$ for rank d over K. At a finite place v let $q_v$ be its norm and $\alpha_{v,i}$ its local parameters, padded with zeros if necessary. Group terms at the same integer **before** measuring them,

$$
 c_\pi(m)=\sum_{q_v^r=m}(\log q_v)\sum_{i=1}^d\alpha_{v,i}^r,\qquad
 -L'/L(s,\pi)=\sum_{m\ge2}c_\pi(m)m^{-s}.
$$

Keep ramified places. Write $\delta=1$ if the completed function has a simple pole at $1+i\tau$, so it has its companion at $i\tau$. Otherwise put $\delta=0,\ \tau=0$. Define

$$
 A(x)=\sum_{m\le x}\sqrt m\,c_\pi(m)
       -\delta\int_1^x u^{1/2+i\tau}\,du,\quad
 P(y)=e^{-y}A(e^y),\quad
 U(X)=2\int_1^X |A(x)|^2\frac{dx}{x^3}=2\int_0^{\log X}|P(y)|^2dy.       \tag{1}
$$

All these quantities retain the label $\pi$. The integral for the pole is $(x^{3/2+i\tau}-1)/(3/2+i\tau)$. Between consecutive integer endpoints the remaining integrals in (1) are elementary. For ζ the coefficients are the von Mangoldt function. For a primitive nonprincipal Dirichlet character they are $\chi(m)\Lambda(m)$.

When there is no pole, for an integer X we can use either expression

$$
 \begin{split}
 U(X)&=\sum_{j=1}^{X-1}(j^{-2}-(j+1)^{-2})|A(j)|^2\\
 &=\sum_{m,n\le X}\sqrt{mn}\,c_\pi(m)\overline{c_\pi(n)}
      \left(\frac1{\max(m,n)^2}-\frac1{X^2}\right).                     \tag{2}
 \end{split}
$$

The subtraction stops the measurement at X. A final atom at X starts contributing just beyond X. The terminal convention in [the full tail formula](Energy.md) continues integrating a frozen prefix to infinity. Both formulas follow by telescoping.

**Seams.** For $1\le a<b$ put $B_a(x)=A(x)-A(a)$. A segment stores

$$
 d=A(b)-A(a),\quad m=a^{-2}-b^{-2},\quad
 h=2\int_a^b B_a(x)\frac{dx}{x^3},\quad
 e=2\int_a^b |B_a(x)|^2\frac{dx}{x^3}.
$$

With incoming sum v, the outgoing sum is $v+d$ and the measured energy is
$m|v|^2+2\Re(\bar v h)+e$. Composing two successive segments gives

$$
 (d_1+d_2,\ m_1+m_2,\ h_1+h_2+m_2d_1,\
   e_1+e_2+2\Re(\overline{d_1}h_2)+m_2|d_1|^2).                       \tag{3}
$$

This law is associative by substitution. Reordering the segments generally changes the answer. For example an impulse of $+1$ at 2 followed by $-1$ at 4 has zero terminal sum. Its energy through 8 is $1/4-1/16=3/16$. Restarting the sum at 4 would incorrectly add $1/16-1/64$. The complex first moment h carries the cross term.

## 2. Doubling the depth

Let $X_k=2^{2^k}$, so the successive cutoffs are $2,4,16,256,65536,\ldots$. Put

$$
 \boxed{\qquad \mathcal S_\pi=\sum_{k=0}^\infty 4^{-k}U_\pi(X_k).\qquad}    \tag{4}
$$

There are four equivalent conditions for a single member.

1. All nontrivial zeros lie on the line $\Re s=1/2$.
2. $U_\pi(X)=O_\pi(1+\log X)$ for $X\ge1$.
3. $\mathcal S_\pi<\infty$.
4. $U_\pi(X)=O_\pi((1+\log X)^b)$ for some fixed finite $b\ge0$.

The easy direction from 2 to 3 uses $4^{-k}\log X_k=2^{-k}\log 2$. If the series converges, each term is at most $\mathcal S_\pi$. Given X choose the first k with $X_k\ge X$. Monotonicity gives $U_\pi(X)\le 4^k\mathcal S_\pi\ll(1+\log X)^2\mathcal S_\pi$. This proves 3 to 4 with $b=2$.

The same structure can be read without ever counting a layer twice. For $y\ge0$ put $k(y)=\min\{k:y\le 2^k\log2\}$. By nonnegativity,

$$
 \mathcal S_\pi=\frac83\int_0^\infty 4^{-k(y)}|P(y)|^2dy
 \asymp\int_1^\infty \frac{|A(x)|^2}{x^3(1+\log x)^2}\,dx.              \tag{5}
$$

Each new layer has received the sum of the weights of all its enclosing cylinders.

### Why convergence forces the critical line

For $\Re w$ sufficiently large, ordinary Laplace integration gives

$$
 \int_0^\infty e^{-wy}P(y)\,dy
  =\frac{F(w)}{1+w},\qquad
 F(w)=-\frac{L'}{L}(1/2+w,\pi)-\frac{\delta}{w-1/2-i\tau}.             \tag{6}
$$

The factor $1/(1+w)$ results from integrating the running sum from $\log m$ to infinity. The integral from 1 in the pole correction gives precisely the second term. This is why the arithmetic formula needs the right pole alone.

Under condition 4 the integral on the left converges absolutely, locally uniformly throughout $\Re w>0$. Indeed on $[j,j+1]$ Cauchy–Schwarz bounds it by $O(e^{-j\Re w}(2+j)^{b/2})$. By uniqueness of meromorphic continuation, the right side has no pole there. A zero of the finite L-function produces a pole with nonzero residue even if the zero has higher multiplicity. The pole of L itself has been removed. Gamma factors are regular and nonzero on this half-plane in the variable s. Thus there are no completed zeros to the right of the line. Reflection proves 1.

This direction needs no zero counting. In particular arbitrarily slow growth such as a power of $\log X$ would be sufficient. Merely observing convergence of the prime series at a fixed point far to the right gives no such bound.

## 3. Why the line gives linear growth

We give uniform details because they allow all ranks to be tested together. Let $Q\ge1$ denote the conductor including the field discriminant factor. Write the completion after splitting complex factors into real gamma factors as

$$
 \xi(s)=((s-1-i\tau)(s-i\tau))^\delta
 Q^{s/2}\prod_{l=1}^D \Gamma_{\mathbb R}(s+\mu_l)\ L(s,\pi),
 \qquad M_\pi=\log Q+\sum_l\log(10+|\mu_l|)+40D.
$$

A nonzero constant multiplying $\xi$ is immaterial. We use the usual order-one entire continuation and reflection $\xi(s)=\epsilon\overline{\xi(1-\bar s)}$, the open-strip location of its zeros, $\Re\mu_l>-1/2$, and $|\alpha_{v,i}|\le q_v^{1/2}$. The definitions, bounds and normalization are given in [Thorner, §3.1 and (3.2)](https://arxiv.org/pdf/2404.06482#page=5). Nonvanishing on the unit edge follows from [Brumley, Corollary 6](https://arxiv.org/pdf/math/0306052#page=14) with the second factor trivial. A unitary norm twist translates the argument vertically and moves the pole pair together. These are the external analytic inputs.

Let $B=\sup_\rho |\Re\rho-1/2|$. The following estimate is uniform even away from RH,

$$
 \int_m^{m+1} |e^{-By}P(y)|^2dy\ll M_\pi^2\qquad(m=0,1,2,\ldots).       \tag{7}
$$

For $B=0$ it proves condition 2 with an absolute constant times $M_\pi^2$.

**Counting ordinates.** At rational prime powers, grouping the places gives
$|c_\pi(m)|\le D\sqrt m\,\Lambda(m)$ because the sum of the residue degrees above a prime is at most $[K:\mathbb Q]$. On $s=10+it$ the Euler logarithmic derivative is $O(D)$. Gamma logarithmic derivatives there cost in total $O(M_\pi+D\log(2+|t|))$, using [DLMF 5.9.13](https://dlmf.nist.gov/5.9.E13). The centered Hadamard identity in [the explicit formula argument](Energy.md) gives
$\Re(\xi'/\xi)(s)=\sum_\rho\Re(1/(s-\rho))$.
Every zero with $|\Im\rho-t|\le1$ contributes at least a fixed positive constant on this line. Thus the count in each such interval, with repetitions, is
$O(M_\pi+D\log(2+|t|))$.

**An exact expansion.** Use a signed list of parameters $\lambda$, with multiplicity,
* $\rho-1/2$ for completed zeros, with positive sign,
* $-1/2-\mu_l-2r$, $r\ge0$, for gamma poles, with positive sign,
* $-1/2+i\tau$ with negative sign if $\delta=1$.

Write $\sum^*$ for this signed sum. Subtract the logarithmic derivatives at $w$ and 1. The linear exponential in the Hadamard expansion disappears. [The digamma series](https://dlmf.nist.gov/5.7.E6) gives the same sign for the gamma list as for the zeros. The right pole was already removed in (6). Hence

$$
 F(w)=F(1)+(w-1)\sum_\lambda^*
         \frac1{(1-\lambda)(w-\lambda)} .                              \tag{8}
$$

The differences converge absolutely away from the poles. Applying (8) at $w=9.5$ bounds $|F(1)|\ll M_\pi$ by the unit counts, the summability of $(1+|\Im\rho|)^{-2}$ over the list, and $O(1)$ per gamma progression. This estimate does not require any local parameter bound stronger than the one above.

Define $f(y)=\sum_\lambda^* e^{\lambda y}/(1-\lambda)$ in local mean square. The precise justification follows below. The inverse transform of (8) divided by $1+w$ gives

$$
 P(y)=F(1)e^{-y}+f(y)-2\int_0^y e^{-(y-v)}f(v)\,dv                     \tag{9}
$$

almost everywhere. In fact the multiplier of the transform of f is $(w-1)/(w+1)$. Formula (9) also covers a parameter $\lambda=-1$, without any division by $1+\lambda$.

**Mean square justification.** Split the zeros into bins $h\le\Im\rho<h+1$, $h\in\mathbb Z$, and let $b_h$ be the sum of $|1-\lambda|^{-1}$ there. Then

$$
 b_h\ll\frac{M_\pi+D\log(3+|h|)}{1+|h|},\qquad
 \sum_h b_h^2\ll M_\pi^2.
$$

For a finite subsum estimate the squared norm on $[m,m+1]$ after multiplication by $e^{-By}$. Majorize the interval by a smooth nonnegative bump translated by m, supported in $[m-1,m+2]$. In a cross term the real exponential has rate between $-2$ and 0. It and its first two derivatives are uniformly bounded on this support for every $m\ge0$. Integrating twice by parts in the frequency difference bounds the integral by $C/(1+|h-h'|^2)$ for bins h and h'. Adjacent bins use the trivial estimate. Summing gives $O(\sum b_h^2)$ by $2ab\le a^2+b^2$ and the summable kernel. Applying the same argument to tails proves convergence in each unit interval, uniformly in m after damping.

For each gamma progression the absolute sum at $y>0$ is at most
$\sum_{r\ge0} e^{-2ry}/(1+2r)\ll1+|\log(1-e^{-2y})|$.
This has bounded squared integral on every unit interval. The single remaining pole is bounded. Thus the damped f has unit-interval norm $O(M_\pi)$. Its Laplace transform for $\Re w>B$ can be obtained by taking limits of finite sums, using Cauchy–Schwarz on each interval and geometric decay. This proves (9) by uniqueness on a common right half-plane. For example apply Fourier uniqueness after one fixed exponential damping. The last convolution in (9), after damping, has kernel $e^{-(1+B)y}$ on $y\ge0$. Splitting into consecutive unit intervals gives the same uniform local bound by summing a geometric series. This proves (7).

## 4. One finite stack at every stage for all ranks

For each k take a finite list $\mathcal F_k$, increasing with k and eventually containing each desired representation up to a unitary norm twist. The choice of schedule does not affect the yes-or-no question. A mathematical exhaustion for all number fields uses fields generated by roots of monic irreducible integer polynomials of degree and coefficient height at most $k+2$, ranks at most $k+2$, and analytic conductor at most $2^{k+2}$ after choosing the representative with central character trivial on the positive real factor. Each field occurs because it has an integral primitive generator. For each fixed field and rank the required finiteness is [Brumley, Corollary 9](https://arxiv.org/pdf/math/0306052#page=17). This specifies finite sets mathematically. It does not provide an algorithm for enumerating every form.

Define an empty maximum to be zero. With the same $X_k$ as before put

$$
 \boxed{\qquad \mathcal S_{\rm all}
   =\sum_{k\ge0}4^{-k}\max_{\pi\in\mathcal F_k}
        \frac{U_\pi(X_k)}{M_\pi^2}.\qquad}                              \tag{10}
$$

Simultaneous RH implies convergence by (7), independently of the size of any list. Conversely every fixed member eventually appears at every stage, so the tail of its own series divided by $M_\pi^2$ is termwise dominated by (10). A vertical translate preserves the real parts of all zeros. Conditions 3 and 1 therefore give the full statement. There is no passage from estimates for a selected sample to all automorphic representations.

For a family without a chosen exhaustion the equivalent test is just (4) for every member. One can also use the supremum over all members in (10) using (7). This latter choice loses finiteness of the per-stage list.

## 5. Only primes for the whole Δ tower

For $t_p=\tau(p)p^{-11/2}$, $b_p=\sqrt p\log p$ write

$$
 K(t,u)=\frac{12}{9-10tu+4(t^2+u^2)}-1,\qquad
 U_\Delta(X)=\sum_{p,q\le X} b_pb_q K(t_p,t_q)
          \left(\frac1{\max(p,q)^2}-\frac1{X^2}\right).                \tag{11}
$$

Only one input trace per prime is needed. The [Lean kernel identity](../Tower.lean) expands (11) as the positive sum with weights $2^{-j}$ of (1) for the prime-only symmetric-power prefixes, $j=1,2,\ldots$. The term at 23 uses its ordinary level-one Euler factor. No reduction modulo 23 enters this real measurement.

For $n=j+1$, the full coefficients satisfy
$|c_j(p^r)|\le n\log p$.
Uniformly in $x=e^y\ge1$, the error in P when keeping only the primes is at most

$$
 \frac n x \sum_{r\ge2,\ p^r\le x}p^{r/2}\log p
 \ll n\left(1+x^{-1/6}\log(2x)\right)\ll n.
$$

Here the square contribution uses $\sum_{p\le\sqrt x}\log p\ll\sqrt x$. For $r\ge3$ there are at most $\log_2 x$ exponents and each prime sum costs $O(x^{1/3})$ before the factor $x^{1/2}$. Consequently both adding and removing the higher powers preserve condition 4. Under simultaneous RH, (7) and $M_j\ll n\log(3+n)$ give a summable majorant after squaring and multiplying by $2^{-j}$. Conversely (11) dominates every weighted single-degree energy. We obtain

$$
 \boxed{\quad \sum_{k\ge0}4^{-k}U_\Delta(2^{2^k})<\infty
       \quad\Longleftrightarrow\quad
       \mathrm{RH}(\mathop{\mathrm{Sym}}\nolimits^j\Delta)\text{ for every }j\ge1.\quad}
$$

The analytic inputs for Δ are [Newton and Thorne, Theorem A](https://arxiv.org/pdf/1912.11261#page=2) and [Thorner, §6](https://arxiv.org/pdf/2002.10450#page=16). The prime-only step uses the actual unitary roots of Δ. We retain all prime powers in (10).

## 6. What an infinite stack measures

If RH holds, one can identify the exact average of the layers for a fixed function,

$$
 \lim_{Y\to\infty}\frac{U_\pi(e^Y)}{2Y}
   =\sum_{\gamma\ {\rm distinct}}\frac{m_\gamma^2}{1+\gamma^2}.          \tag{12}
$$

In (9) every gamma term and the left pole decay in mean square, by the bound in §3 and the strict inequality on the real shifts. For a zero at $1/2+i\gamma$ the coefficient of $e^{i\gamma y}$ after the convolution becomes $-1/(1+i\gamma)$. The remaining term is proportional to $e^{-y}$ for each frequency. In a finite list distinct frequencies have zero cross average, and coincident frequencies add their multiplicities. The uniform local mean-square tail estimate passes this identity to the infinite list. This proves (12) for the full powers. Removing squares can change the constant.

The proof isolates the outstanding arithmetic challenge. Show that the accumulated squared running sums in (1) grow at most polynomially in depth, or show directly that (4) converges, without assuming zero locations. Multiplying each layer by an arbitrarily fast decaying weight could force convergence for unrelated reasons. The fixed factor $4^{-k}$ and the doubled log depth prevent that escape.

## 7. Sensitivity at every sufficiently large cutoff

In fact

$$
 \boxed{\displaystyle \lim_{X\to\infty}
     \frac{\log(1+U_\pi(X))}{2\log X}=B.}                                \tag{13}
$$

The same conclusion holds for (11) with B the supremum over the whole positive Δ tower. A fixed polynomial bound in log depth need only hold along an unbounded sequence of cutoffs. Here and throughout, "polynomial in depth" means $O((1+\log X)^b)$.

The upper bound follows by summing (7). When $B=0$ the lower bound follows from nonnegativity. For the other case we spell out how to avoid any spacing hypothesis or an assumption that a largest displacement is attained.

Apply the convolution in (9) first to a finite list of zero terms. For a single $\lambda=\rho-1/2$ the result is

$$
 -\frac{e^{\lambda y}}{1+\lambda}+\frac{2e^{-y}}{1-\lambda^2}.
$$

The boundary terms are absolutely summable by the unit counts. For $y\ge1$ the gamma series and the single pole, including their convolutions, are bounded by $O(M_\pi)$. This follows by separating $0<y\le1$ where the logarithmic singularity is integrable. In local mean square we obtain

$$
 P(y)=-\sum_\rho\frac{e^{(\rho-1/2)y}}{1+\rho-1/2}+O(M_\pi)\qquad(y\ge1).
$$

For $0<\eta<1/2$ let $v_N$ be the density of a sum of N independent uniforms on $[1-2\eta,1]$. Its support lies in $[N(1-2\eta),N]$, its squared integral is at most $1/(2\eta)$ by convolution, and its transform is $J(z)^N$ with

$$
 J(z)=e^{(1-\eta)z}\frac{\sinh(\eta z)}{\eta z},\qquad J(0)=1.
$$

Pair $P(y)$ with $v_N(y)e^{-ity}$. For N sufficiently large the result is

$$
 -\sum_\rho \frac{J(\rho-1/2-it)^N}{1+\rho-1/2}+O(M_\pi).
$$

The pairing is continuous on the relevant compact interval in mean square. The resulting series converges absolutely because $J(x+iu)=O_\eta((1+|u|)^{-1})$ uniformly for $|x|\le1/2$.

Choose a zero with displacement $x_0>0$ on the right and ordinate $\gamma_0$. Fix any $1<q<J(x_0)$. In a small compact interval around $\gamma_0$ with nonempty interior this zero's modulus profile exceeds q. Only finitely many distinct zeros can reach q anywhere in that interval. Each squared modulus profile is real analytic in t. It has a unique global maximum at the ordinate, by strictness of the integral triangle inequality on an interval of positive length. Its peak height strictly increases with the real displacement. Hence no two distinct zeros have identical profiles. Avoid the finitely many pairwise tie sets in the interval and fix a single t with unique largest profile. Repeated copies of that zero add with the same coefficient. All other terms are exponentially smaller, using two powers of J for uniform summability. The absolute pairing therefore exceeds $q^N$ for all sufficiently large N.

Cauchy–Schwarz now gives $U_\pi(e^N)\ge4\eta q^{2N}$. Use $N=\lfloor\log X\rfloor$ and monotonicity. Let $q$ increase to $J(x_0)$ and use $\log J(x_0)\ge(1-\eta)x_0$. Taking $\eta$ down to zero, then taking the supremum over the right-hand zeros, proves (13).

In the prime-only Δ case the omitted powers cost a bounded amount per fixed degree in the pairing. The upper bound sums by the uniform estimates of §5. For the lower bound choose any one fixed degree and retain its positive weight before taking the supremum. This also works for the normalized maximum in (10) along its stages. Thus every failed family member eventually forces the terms of its stack to grow, even after the factor $4^{-k}$.

One caution about (4) is purely elementary. An unspecified polynomial bound implies convergence here through (6) and (7). For an arbitrary increasing sequence that implication could fail. For example $U(X)=(\log X)^2$ makes the weighted terms in (4) constant.

## 8. A finite test on Δ

The first five stopped cylinders in (11) give these enclosures. The last column reports the energy before applying the weight $4^{-k}$.

| k | X | Primes strictly before X | $U_\Delta(X)$ |
|---:|---:|---:|---|
| 0 | 2 | 0 | 0 |
| 1 | 4 | 2 | $(0.12140447768,0.12140447769)$ |
| 2 | 16 | 6 | $(0.96880584372,0.96880584373)$ |
| 3 | 256 | 54 | $(5.1125264343,5.1125264344)$ |
| 4 | 65,536 | 6,542 | $(12.909637024,12.909637026)$ |

Thus $0.22121297981<\sum_{k=0}^4 4^{-k}U_\Delta(X_k)<0.22121297983$. This is a lower bound on the infinite sum with an interval for its first five terms. It gives no upper bound on the rest.

[The calculation](../checks/delta/NestedTest.py) uses [the integer table and rounding argument](Tower.md) through degree 80 with the nonnegative prefactor $\sqrt p\log p$. Stopping at X replaces the last prefix weight by $1/p_{\rm last}^2-1/X^2$. The norm of an impulse at p is now $\sqrt{1/p^2-1/X^2}\le1/p$, so all the previous error bounds still apply. These [integer enclosures](../checks/delta/NestedTest.json) include the infinite tail in degree at each cutoff. A separate floating-point check uses the closed pair formula through X = 256.
