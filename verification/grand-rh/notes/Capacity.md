# The capacity of one complex reading in each late window

[Arithmetic transform](Energy.md) · [Capacity and allocation identities](SplitBudget.md) · [Joint price for the same word](JointPrice.md) · [Prime experiment](../checks/delta/ProbeTest.json)

I keep one complex reading of the original arithmetic sum in every window. I let the new positions and weights depend on that reading. I charge their quadratic energy and count their positions. This leaves out the work of obtaining the original reading. The other frequencies can change.

In a block of $M=2^k$ windows, $k\ge1$, I allow one position per window and a pool of K extra positions for the block. On the corresponding RH the minimum total energy satisfies
$$
 \boxed{Q_M(K)\asymp\frac{M}{K+\sqrt M}+\frac1{\sqrt M}.}
$$
The constants depend on the fixed function and the fixed smoothing width $0<a<1$. They work for all nonnegative integers K in every sufficiently late block. I can attain this order by allocating positions after each reading, without seeing future readings. Even an unlimited pool leaves an exponentially growing bill in every sufficiently late block if RH fails.

Consequently, for any prescribed pools,
$$
 \sum_{k\ge1} Q_{2^k}(K_{2^k})<\infty
 \quad\Longleftrightarrow\quad
 \mathrm{RH}\quad\text{and}\quad
 \sum_{k\ge1}\frac{2^k}{K_{2^k}+2^{k/2}}<\infty .
$$
The convergence of the arithmetic series on the left remains to be proved independently for any schedule passing the numerical test.

## The reading and the admissible weights

Take $M=2^k,\ M\le N<2M$, with
$$
 u_N=(N-M+1/2)/M,\qquad t_N=\log(u_N/(1-u_N)),\qquad c_N=|D_N(t_N)|.
$$
Use the full corrected arithmetic transform of [Energy (4)–(5)](Energy.md), with the spline density $w_N$ of N independent uniforms on $[1-a,1+a]$. Its transform is $H(z)^N$ where $H(z)=e^z\sinh(az)/(az)$. Alternatively use the paired Δ prime-only transform from that note, or the cubic prime-only transform
$$
 D_N(t)=\sum_{p\ne23}
 (1-\#\{z\bmod p:z^3-z-1=0\})\,(\log p)p^{-1/2-it}w_N(\log p).
$$

For the full transform I assume the hypotheses of [Energy](Energy.md), including its pole correction and nonempty zero set. For paired Δ I use the product of the first and third symmetric powers, with prime amplitudes $\tau(p)(\tau(p)^2-p^{11})(\log p)w_N(\log p)/p^{17}$. For the cubic I use the standard two-dimensional Artin function identified in [MatchingBudget](MatchingBudget.md). RH refers to the chosen completion, hence to both factors in the paired case. I use the same spline for all three cases.

In each window choose up to $b_N\ge1$ distinct real log addresses $x_i\in[(1-a)N,(1+a)N]$ and complex weights $z_i$. Impose
$$
 \sum_i z_i e^{-it_Nx_i}=D_N(t_N),\qquad
 E_N=\sum_{i,j}z_i\overline{z_j}e^{-|x_i-x_j|}.
$$
I minimize $\sum_N E_N$ subject to $\sum_N(b_N-1)\le K$. The kernel is centered at frequency zero. I give sharp constants below for this choice of freely placed complex weights. The stronger requirement to keep a subset of literal signs in the cubic leads to [a different optimization](JointPrice.md).

## The contributions of the zeros

Write $m_\gamma$ for the multiplicity at $1/2+i\gamma$ of the corresponding completed function or pair. On RH define $d_\gamma$ by the following table, including the ordinate 0 even when absent and allowing terms of weight zero.

| Data | Noncentral $d_\gamma$ | $d_0$ |
|---|---:|---:|
| Full corrected | $-m_\gamma$ | $-m_0$ |
| Paired Δ primes | $-m_\gamma$ | $1-m_0$ |
| Cubic primes | $m_\gamma$ | $m_0+1/2$ |

For every fixed A the expansion on RH is
$$
 D_N(t)=\sum_\gamma d_\gamma H(i(\gamma-t))^N+O_A(M^{-A}),
 \qquad |t|\le\log(2M).
                                                                    \tag{1}
$$
The full error follows from the gamma shift in Energy. For the paired primes use the prime square mean $-2$ in [Energy, square correction](Energy.md). Here a pointwise estimate is needed, so we justify both prime corrections.

For the cubic set $\chi(g)=\#\mathrm{fix}(g)-1$. The full coefficient at $p^2$ uses $\chi(g_p^2)$. Its values at the identity, a transposition and a three-cycle are $2,2,-1$, of mean $(2+6-2)/6=1$. For the fixed splitting field [Thorner and Zaman, Corollary 1.3](https://arxiv.org/pdf/1803.02823#page=3) gives errors saving every fixed power of the logarithm in the prime count for each conjugacy class. Any exceptional zero there is fixed and strictly below 1. Partial summation therefore gives
$$
 \sum_{p\le X,\ p\ne23}\chi(g_p^2)\log p
 = X+O_B(X(\log X)^{-B})
$$
for every fixed B. For either case integrate the square summatory function against $x^{-1-2it}w_N(2\log x)$. If the leading coefficient is c, the main term is $cH(-it)^N/2$ by $y=2\log x$. On the support $\log x\asymp_a M$. Integration by parts bounds the error by $O_{a,B}((1+|t|)M^{-B})$, since $\int w_N=1$, $\int|w_N'|\le1/a$ by taking the difference of translates, and the boundary values vanish. This is adequate for (1) without any hypothesis about spacing. Higher powers cost exponentially little in total variation by the convergent majorant $\sum_p\sum_{r\ge3}(\log p)p^{-r(1/2-\epsilon)}$ for $0<\epsilon<1/6$, retaining the factor $e^{-\epsilon(1-a)N}$. Powers of 23 in the cubic case are likewise negligible by the fixed-prime geometric series. The cubic sign is the **negative** of the standard trace, so passing from the full transform to the signed prime transform negates the full sum and adds the removed squares. This gives the positive half in the table. The same corrections hold regardless of RH, with displaced profiles in the full explicit formula.

## A deterministic sampling limit

Set $u_\gamma=e^\gamma/(1+e^\gamma)$. For $p=1,2$ and any bounded continuous function f define
$$
 L_p(f)=\frac{\sqrt{6\pi/p}}{a}
   \sum_{\gamma}|d_\gamma|^p f(\gamma)
           \frac{u_\gamma(1-u_\gamma)}{\sqrt{1+u_\gamma}} .
$$
Then on RH
$$
 \frac{1}{\sqrt M}\sum_{M\le N<2M}c_N^p f(t_N)\longrightarrow L_p(f).   \tag{2}
$$
For $f=1$ the constants are positive. The full case has a zero by hypothesis. The cubic retains the central half. For the pair there are infinitely many zeros by the gamma growth argument in [Tower](Tower.md), so I need no assumption about the central order.

To prove it, write $t(u)=\log(u/(1-u))$, so $t'(u)=2+2\cosh(t(u))$. In a unit bin $[j,j+1)$ consecutive probes are separated by at least $c e^{|j|}/M$. There are only $O(\log M)$ occupied bins. The local zero count bounds the mass of ordinates within distance 2 of a bin by $O(\log(3+|j|))$. In that range $|\mathop{\mathrm{sinc}}\nolimits(a(\gamma-t))|^N\le e^{-c_a M(\gamma-t)^2}$ with a fixed positive constant by compactness and the expansion at zero. Outside the range leave two inverse-linear factors to sum the tail and bound the remaining powers geometrically. The sum over probes in a bin of any one Gaussian is $O_a(1+\sqrt M e^{-|j|})$, by comparison on both sides of its peak with the integral divided by the minimum spacing. Hölder over the local ordinates, or simple summation at $p=1$, bounds the bin contribution for bounded f by
$$
 O_{a,f}\big(\log^p(3+|j|)(1+\sqrt M e^{-|j|})\big)
$$
with constants depending also on the fixed input. After division by $\sqrt M$ the sum of the terms from 1 tends to zero over all occupied bins. The remaining bound has uniformly small tails in j. This is why the logit grid removes logarithmic losses.

On a fixed compact t interval whose endpoints avoid ordinates, choose disjoint neighborhoods of its finitely many distinct retained ordinates. Other terms there are exponentially small apart from the error in (1). Away from the neighborhoods all terms are negligible. Put $v=\sqrt M(u_N-u_\gamma)$. On bounded v intervals, $N/M\to1+u_\gamma$ uniformly and
$$
 |H(i(\gamma-t_N))|^{pN}
 \longrightarrow
 e^{-pa^2(1+u_\gamma)t'(u_\gamma)^2v^2/6}.
$$
The mesh in v is $M^{-1/2}$ with an immaterial offset. Gaussian domination bounds the tails in v. The Riemann integral and then the bin-tail estimate prove (2). This argument also works for a bounded multiplier continuous jointly in $(t_N,N/M)$, evaluated in the limit at $(\gamma,1+u_\gamma)$.

## The minimum with a pool of K extra positions

By [SplitBudget §6, equation (9)](SplitBudget.md), the minimum at fixed ordered positions is $c_N^2/C$, where
$$
 C=1+\sum_{i<b_N} g(t_N,x_{i+1}-x_i),\qquad
 g(t,h)=\frac{\cosh h-\cos(th)}{\sinh h}.
$$
I allow zero gaps with $g(t,0)=0$ to represent unused positions. Let $C_N(b)$ be the maximum with b positions, attained on the compact simplex of nonnegative gaps with sum at most $2aN$. The bounds
$\tanh(h/2)\le g(t,h)\le (1+t^2)\tanh(h/2)$ there give, using equal gaps for the lower bound,
$$
 c_a\min(b,N)\le C_N(b)\le 1+(1+t_N^2)\min(b-1,aN).
$$
Define
$$
 \kappa(t)=\sup_{h>0}g(t,h)\ge1.
$$
It is continuous, since g extends continuously to the compactified gap interval with values 0 and 1 at its ends, uniformly on compact t sets. Always $C_N(b)\le b\kappa(t_N)$. If $b\to\infty$ and $b/N\to0$, then $C_N(b)/b=\kappa(t_N)+o(1)$ on compact t sets. For any accuracy, a finite upper bound on the needed near-maximizing gap works uniformly by the same compactification, so one can repeat such a gap $b-1$ times.

I now prove the stated order on RH, uniformly in K,
$$
 Q_M(K)\asymp\frac{M}{K+\sqrt M}+\frac1{\sqrt M}.                      \tag{3}
$$
For the lower bound, near one retained ordinate at bounded t there are $\gg\sqrt M$ hits with $c_N\gg1$ by the bounded-v argument. Choose a subset J of these hits with $|J|\asymp\sqrt M$. Since $\sum_{J} b_N\le K+|J|$, Cauchy–Schwarz gives $\sum_J c_N^2/C_N(b_N)\gg |J|^2/(K+|J|)$. Also $C_N(b_N)\ll M$ there, giving the second term of (3).

For the [online rule in SplitBudget §6](SplitBudget.md) with $w=\sqrt M$, take $S_N=\sum_{i=M}^N c_i$, $S_{M-1}=0$, and $f(x)=x/(1+x)$. After reading $c_N$, allocate
$$
 b_N=1+\left\lfloor(K+1)
             \big[f(S_N/\sqrt M)-f(S_{N-1}/\sqrt M)\big]\right\rfloor .
$$
The integer total extras are strictly below $K+1$. By (2) the argument stays in a bounded interval, so $b_N\gg1+(K+1)c_N/\sqrt M$. The implied constant need not be known by the allocator. Equal gaps cost at most a constant times $\sum c_N^2/b_N+M^{-1}\sum c_N^2$. The first sum is $O(\sqrt M)$ and also $O(M/(K+1))$ by (2), proving (3). This rule observes the current reading before charging that window.

Off RH the fixed winning interval of [Energy](Energy.md) gives $c_N\gg r^N$ with $r>1$ on a fixed bounded t interval for every large N. The prime corrections above are bounded. Every sufficiently large logit block has a positive proportion of its samples there. Even unbounded budgets leave $C_N\ll M$ on that interval. Therefore the sum of optimal block prices converges exactly under RH together with $\sum_{M=2^k}M/(K_M+\sqrt M)<\infty$. This criterion concerns a fixed arithmetic member at a time.

## Sharp constants for the offline optimum

These limits on RH concern the optimum with the whole block visible. The causal bound (3) only asserts the order.

**Intermediate budgets.** If $K/\sqrt M\to\infty$ and $K/M^{3/2}\to0$, then
$$
 \boxed{\displaystyle \frac{K}{M} Q_M(K)\longrightarrow L_1(\kappa^{-1/2})^2 .}      \tag{4}
$$
To prove the lower bound, restrict to finitely many retained ordinates and their neighborhoods $|\sqrt M(u_N-u_\gamma)|\le R$ with fixed R. The index set I has size $O_R(\sqrt M)$ for the fixed list. Since $C_N(b_N)\le \kappa(t_N)b_N$,
$$
 Q_M(K)\ge \frac{(\sum_{I}c_N/\sqrt{\kappa(t_N)})^2}{K+|I|}.
$$
Use the local Riemann limit and exhaust the ordinates and R after taking the liminf. It is important here to count the free initial positions only on I.

For the upper bound put $r_N=c_N/\sqrt{\kappa(t_N)},\ S=\sum r_N\sim L_1(\kappa^{-1/2})\sqrt M$ and allocate $b_N=1+\lfloor Kr_N/S\rfloor$. On the same finite neighborhoods $c_N$ is bounded above and away from zero for large M. Thus $b_N\to\infty$ and $b_N/N\to0$ uniformly there. The near-maximizing gap construction gives cost there at most
$$
 (1+o(1))\frac S K\sum_{I} r_N .
$$
On the complement use equal gaps and $b_N\ge Kr_N/S$. Its cost is bounded by a constant times
$$
 \frac S K\sum_{N\notin I} c_N\sqrt{\kappa(t_N)}+\frac1M\sum_N c_N^2.
$$
A zero reading costs zero. The second term is $o(M/K)$. The first normalized sum $M^{-1/2}\sum_{N\notin I}c_N\sqrt{\kappa(t_N)}$ becomes arbitrarily small by widening the finite neighborhoods in the limit. Indeed $\sqrt{\kappa(t)}\le1+|t|$, and the bin estimate still works with an additional factor $1+|j|$, since the grid stops at $O(\log M)$. These limits prove (4).

**Small budgets.** If $K=o(\sqrt M)$, then $Q_M(K)/\sqrt M\to L_2(1)$. The one-atom allocation gives the upper bound. A competing allocation changes at most K windows, with bounded $c_N$ in any fixed compact frequency range by (1). The complementary price divided by $\sqrt M$ has arbitrarily small limsup by the bin estimate.

**Saturated budgets.** If $K/M^{3/2}\to\infty$, then
$$
 \sqrt M\, Q_M(K)\longrightarrow
 \frac{\sqrt{3\pi}}{a^2}\sum_\gamma
 \frac{|d_\gamma|^2 u_\gamma(1-u_\gamma)}
      {(1+\gamma^2)(1+u_\gamma)^{3/2}} .
$$
The lower bound uses $C_N\le1+(1+t_N^2)aN$ and (2). For the upper bound use the same allocation $1+\lfloor Kr_N/S\rfloor$. On each fixed I one has $b_N/N\to\infty$ uniformly. Equal gaps use $g(t,h)=(1+t^2)h/2+O_I(h^3)$, hence reach this capacity to relative error tending to zero. On the complement the term involving $S/K$ is now $O(M/K)=o(M^{-1/2})$, while $M^{-1}\sum_{N\notin I}c_N^2$ is arbitrarily small relative to $M^{-1/2}$ in the exhaustion limit.

The two transition regimes $K\asymp\sqrt M$ and $K\asymp M^{3/2}$ are covered by (3). No sharp transition constants are claimed.

## Equal allowances and the frequency range

If every window gets the same allowance $b_M\ge1$, I obtain on RH
$$
 Q_M^{\rm equal}(b_M)\asymp\frac{\sqrt M}{b_M}+\frac1{\sqrt M}.
$$
The upper bound follows from (2) with $p=2$ and equal gaps. The lower bound uses the same $\gg\sqrt M$ readings at bounded frequencies as in (3). Thus equal allowances $\lceil\sqrt M\,k^\beta\rceil$ and pooled extras $K_M=\lceil M k^\beta\rceil$ both give order $k^{-\beta}$ for fixed $\beta\ge0$. In either case the sum converges on RH exactly for $\beta>1$. Pooling lets me spend many more positions on the windows with a large reading.

The $\sqrt M$ here comes from counting samples inside a profile of width $M^{-1/2}$ at a fixed ordinate. My logit grid has $|t_N|\le\log(2M)$ and no adjustable frequency cutoff. In [MixedScan](MixedScan.md) the **uniform part** of the mixed distribution has half-width $T=M^{1/4}$ in the first statement. Its proof allows $M^{1/4}\le T\le M^{1/2}$ with additive matching error $O(k^2/T)$. [JointPrice §5](JointPrice.md) uses $T=M^{1/2}$, giving the smaller error $O(k^2/\sqrt M)$. The pure logit choice $q_k=1$ is independent of T in either schedule.

## Restricting the sites to cubic primes

For the cubic, the pooled and equal orders on RH still hold with complex reweighting on eligible C or S primes. Use the separated interior sites of [SplitBudget §6](SplitBudget.md) on the interval of length $2aN$. The [fixed-field prime counts](MatchingBudget.md) give primes of both types within log distance $N^{-2}$ of each chosen site, since the counting error saves every fixed power of the logarithm. This gives $\gg_a\min(b,N)$ sites with gaps bounded below, using at most b positions. The capacity lower bound follows from $g(t,h)\ge\tanh(h/2)$. The unrestricted lower price remains valid. I make these assertions for sufficiently late blocks. A finite prefix can use the original record separately.

Even real reweighting with the original signs suffices **up to a constant multiple of the number of sites**. For $M\ge2$, $|t_N|\ge2/M$. Set $d=\min(aN/2,\pi/(2|t_N|))$, so $|\sin(t_N d)|$ is bounded below by a positive constant depending on a. Choose $j\asymp_a\min(b,N)$ sites separated by at least 1 inside the first half of the window with a margin, and also their translates by d. A pair of phases at these sites is a real basis of the plane with uniformly bounded inverse. Use each pair to deliver $D_N(t_N)/j$. To enforce the signs, at each of the two addresses take both a C and an S prime in a log neighborhood of radius $N^{-2}$, making all choices distinct. Their four signed unit directions approximate two opposite pairs, with error $O(N^{-2}\log N)$. The convex hull therefore contains a fixed-radius disk around zero. Nonnegative multiples of the signed directions give the desired reading with coefficient magnitudes $O_a(c_N/j)$. This convex hull claim follows by considering projections onto every unit vector. The unperturbed four directions have a uniform positive supporting value in each direction, which can decrease by at most the perturbation. Each of the four lists has bounded kernel row sums by the spacing. The triangle inequality over the four lists bounds energy by $O_a(c_N^2/j)$. This argument uses real multipliers of the arithmetic signs. It does not force the original sizes.

## What the finite comparison measures

[ProbeTest.py](../checks/delta/ProbeTest.py) and its [recorded values](../checks/delta/ProbeTest.json) use eligible prime positions with complex reweighting for the cubic and paired Δ at $a=1/2$. For each family the complete blocks are $M=2,4$ with $K=M,2M,4M$. The program maximizes capacity over subsets of each size by adding one last gap at a time. The partial block at $M=8$ is excluded.

I distinguish two comparisons in those twelve floating-point cases.

* The rule used to prove (3) rounds each offer down and can leave extras unused. Comparing `online` with `equal_at_online_spend` at the same realized spend gives seven lower costs and five ties. Some different advertised budgets produce identical allocations.
* The cumulative rule rounds the running total of offers down, carries unfilled requests forward and spends the remainder in the last window in these examples. Comparing `cumulative` with `equal_full` gives two lower costs, one tie and nine higher costs. For example the cubic at $M=2,\ K=2$ costs about $0.652067$ with counts $(1,3)$ against $0.723153$ with $(2,2)$. At $K=4$ the order reverses, with $0.628269$ against $0.579823$.

These examples give no general inequality between online and equal allocation at a fixed finite stage. [Capacity.lean](../Capacity.lean) checks minimization in diagonal coordinates, one elimination step and gap bounds. [OnlineBudget.lean](../OnlineBudget.lean) checks the allocation rule, its budget and finite price inequalities. The sampling limit, the prime construction and the sharp asymptotics are written proofs.
