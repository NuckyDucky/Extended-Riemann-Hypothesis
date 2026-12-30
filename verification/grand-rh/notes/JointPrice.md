# How much matching price buys a lower quadratic price?

[Definitions of the cubic observation and matching price](MatchingBudget.md) · [One increasing scan](MixedScan.md) · [How many letters the reading needs](LetterCost.md) · [Finite dual inequality](../JointPrice.lean)

## The answer for one and the same word

For the discriminant $-23$ cubic of [MatchingBudget](MatchingBudget.md), I write $y_p=\log p$, $g(y)=yw_N(y)$, $z=1/2+it$, $b=|z|$. The smoothing density $w_N$ is the N-fold convolution of the uniform density on $[1/2,3/2]$. Write $I=[N/2,3N/2]$. Use any subset J of the distinct primes other than 23 in this interval of log addresses. A prime carries its original coefficient $\sigma_p=1-\#\{x\bmod p:x^3-x-1=0\}$. T primes have zero weight. Use each chosen C once with sign $+1$, each chosen S once with sign $-2$. Define
$$
 V(y)=\sum_{p\in J,\ y_p\le y}\sigma_p,\qquad
 \mu=\sum_{p\in J}\sigma_p g(y_p)e^{-y_p/2}\delta_{y_p},\qquad
 D(J)=\int e^{-ity}\,d\mu(y).
$$
Fix $d=D(\mathrm{all})$, $c=|d|$. Charge **both** prices to J,
$$
 W(J)=\min_s\int_I |V-s|e^{-y/2}\,dy,\qquad
 E(J)=\iint e^{-|u-v|}\,d\mu(u)\,d\mu(v).
$$
E includes the entire terminal tail of the weighted prefix. W uses a single centering constant across the whole original window. I let the choice of J depend on the one complex target. The proofs do not charge for computing it, storing prime indices, or restoring any other observation. Reuse between different windows is allowed.

**Single-window tradeoff.** Set $\epsilon=e^{-N/3}$ or $N^{-3}$, $a=1/2$. Work on the standard cubic RH with the analytic inputs of [MatchingBudget](MatchingBudget.md) and [MixedScan](MixedScan.md). For $\kappa/N\le |t|\le\sqrt N$ with fixed $\kappa>0$, $c\ge2\epsilon$, and **any** $A\ge A_0$ for a sufficiently large absolute constant, set
$$
 H_N(A)=\sqrt{1+\min\{N,\log A\}}.
$$
Uniformly at sufficiently large N,
$$
 \boxed{\displaystyle
 \min_{\substack{|D(J)-d|\le\epsilon\\
             W(J)\le A c/(\sqrt N b)}}
 E(J)\ \asymp\
 \frac{c^2}{b^2\sqrt N\,H_N(A)} .}                                      \tag{1}
$$
The constants are independent of A, c, and the window. Bounded price multiples, powers of N, and arbitrarily large allowances are all covered. The coefficient of the logarithm inside the order bound is not being optimized. The lower bound needs no RH. The construction also works for $\epsilon<c<2\epsilon$ as an upper bound. Use the empty set when $c\le\epsilon$. No positive lower bound in terms of c alone is then possible.

There is a useful equivalent interpretation. Allow a factor R improvement in the *order* of the quadratic price relative to a constant matching multiple. Up to absolute constants in the exponents this costs $\exp(\Theta(R^2))$ times the matching scale, up to $R$ of order $\sqrt N$. At that point the finite length of I prevents any further order improvement.

## 1. Estimates for the actual spline

For absolute positive constants, uniformly for large N and all y in I,
$$
 |g(y)|+|g'(y)|\le C\sqrt N\,e^{-c_1(y-N)^2/N}.                              \tag{2}
$$
For some small fixed $\eta>0$ and $|y-N|\le 2\eta N$,
$$
 g(y)\ge c_2\sqrt N\, e^{-C_2(y-N)^2/N},\qquad
 |g'(y)/g(y)|\le C_3(|y-N|/N+N^{-1/2}).                                  \tag{3}
$$
Here and below constants with subscripts are unrelated to the target magnitude c.

For details, let $\Lambda$ be the logarithm of the moment generating function of one step as in [LetterCost](LetterCost.md). Exponential tilting by u gives a density $w_{N,u}=e^{uy-N\Lambda(u)}w_N$. Uniformly for u in a fixed compact interval about zero, the centered one-step characteristic function has modulus bounded by $e^{-c_4 v^2}$ near zero, strictly below one on every compact annulus, and $O(1/|v|)$ at infinity. These statements follow from the positive variance, continuity, the interval support and direct integration. Fourier inversion gives $\|w_{N,u}\|_\infty=O(N^{-1/2})$, $\|w_{N,u}'\|_\infty=O(N^{-1})$ uniformly. Indeed integrate the Gaussian and its product with $|v|$, reserving four factors for integrability outside the small interval. At $y=N\Lambda'(u)$ the density times $\sqrt N$ converges uniformly to $1/\sqrt{2\pi\Lambda''(u)}$ by the same argument after rescaling. For (2) use $u=\delta (y-N)/N$ for small fixed $\delta>0$ and $\Lambda(u)\le u+C u^2$. For (3) solve $\Lambda'(u)=y/N$. Strict convexity gives $|u|\ll|y-N|/N$ and $0\le u y/N-\Lambda(u)\ll ((y-N)/N)^2$. Undo the tilt in the density and its derivative. The estimates follow since $y\asymp N$.

## 2. Lower bound by cutting off the tails

For any smooth compactly supported complex test $\psi$ and finite real atomic measure $\mu$,
$$
 \left|\int\psi\,d\mu\right|^2
 \le \frac{E}{2}\int_{\mathbb R} (|\psi|^2+|\psi'|^2)\,dy.                \tag{4}
$$
Indeed put $F(y)=\int_{u\le y}e^{u-y}d\mu(u)$. Direct integration gives $E=2\int F^2$. Between atoms $F'=-F$, with jump equal to the atom at each site. Thus $\int\psi\,d\mu=\int(\psi-\psi')F$, and the mixed term in $\int|\psi-\psi'|^2$ integrates to zero. Piecewise smooth continuous tests work as well.

Take a smooth cutoff $\chi=1$ on $|y-N|\le R$, zero outside $2R$, with $|\chi'|\ll1/R$, where
$R=C_4\sqrt{N(1+\log A)}$. The dropped part of the reading is bounded by
$$
 \left|\int (1-\chi)e^{-ity}\,d\mu\right|
 \le W\sup_y e^{y/2}|((1-\chi)g e^{-zy})'|
 \le C W b\sqrt N e^{-c_1 R^2/N}.
$$
This uses ordinary summation by parts with the *same* s as in W, since the test vanishes at the boundaries. Choose $C_4$ large enough that the loss is at most $c/4$. If R exceeds N take R=N, which drops nothing. The retained reading is at least $c/4$ in modulus. Take $\psi=\chi e^{-ity}$ in (4), whose integral there is $O(b^2 R)$. This proves the lower bound in (1). Taking just $R=N$ proves the unrestricted floor $E\gg c^2/(b^2 N)$.

## 3. Spread a balanced word through the useful part of the window

Take $R=\delta_0\sqrt N H_N(A)$ with a sufficiently small **fixed** $\delta_0>0$. The interval $[N-R,N+R]$ is inside (3). I first choose $\delta_0$ small, and then choose $A_0$ large depending only on the fixed constants. I need $\sqrt N\le R\le\eta N$ for large N, $C_2 R^2/N\le (1+\log A)/2$, and $C_2 R^2/N\le N/100$. These requirements are compatible. I may also take $\eta<1/12$. The bound $|g'/g|$ on the interval can be made as small as needed by making $\delta_0$ small.

Tile it with equal cells of length $h\asymp N^{-3}$ by rounding the number of cells upward. For a cell with center y take endpoint neighborhoods of radius $N^{-6}$ about $y\pm h/4$. Choose disjoint triples of distinct primes in **both** orientations. One orientation has two C primes on the left and an S on the right, the other interchanges left and right. For each orientation take
$$
 K_y=\left\lfloor\frac{D c\,e^{y/2}}{R b g(y)}\right\rfloor
$$
triples for a sufficiently large fixed D. I verify that every cell can supply them. Under RH the [pointwise profile estimate](MixedScan.md) gives $c\ll\log(3+|t|)$. The real quantity being rounded tends to infinity exponentially even for $c>e^{-N/3}$, by $y\ge(1-\eta)N$. By (3) it is at most $e^{y/2+N/100}$ times a polynomial in N. Each endpoint interval has $\gg e^y/N^7$ eligible primes of **each** class by the fixed-field estimate in [MatchingBudget](MatchingBudget.md). Thus no repeats are needed. All triples balance within their cell. Any subset of these triples has
$$
 B(y)=e^{-y/2}V(y),\qquad
 |B(y)|\ll\frac{D c}{R b g(y)}
$$
inside the tiled region and B zero elsewhere, since at most $2K_y$ triples are open in one cell, each with partial balance of magnitude at most two. Variation of g on a cell is bounded by (3). With the centering s equal to zero this gives
$$
 W\le \int |B|\ll\frac{D c}{\sqrt N b}\exp(C_2 R^2/N)
             \le\frac{A c}{\sqrt N b} .                                \tag{5}
$$
The last inequality uses $A_0$ large enough.

There is also a bound for E before choosing the subset. In the sense of measures,
$\mu=(gB)'+(g/2-g')B$. Solving $F'+F=\mu$ gives
$$
 F=gB-e^{-y}\int_{-\infty}^y e^u(g/2+g')(u)B(u)\,du .
$$
The convolution kernel $\mathbf1_{y\ge0}e^{-y}$ has integral 1. Cauchy–Schwarz against the kernel followed by integration shows it contracts the squared integral. By (3),
$$
 E=2\int F^2\ll\int |gB|^2\ll D^2 c^2/(R b^2).                         \tag{6}
$$
This estimate counts the true signed cost even inside the triples. An exact return of the integer balance need not cancel the weighted terminal prefix.

## 4. Retain the complex value with the same triples

This part is needed since merely balancing signs can give the wrong reading. Put $s=tR,\ m=\min(1,|s|)$, and identify a complex number with its two real coordinates. Rotate by $e^{itN}\overline z/b$ and then multiply the imaginary coordinate by $1/m$. The image of d has norm $O(c)$. For $|s|\ge1$ this is immediate. For $|s|<1$, $|t|\le1/\sqrt N$. The [cubic central formula](MatchingBudget.md) gives $e^{itN}d=d_0\mathop{\mathrm{sinc}}\nolimits(at)^N+O_L(N^{-L})$ for every fixed L and $d_0\ge1/2$. Its real main term is bounded below. The resulting transverse component is $O(|t|+N^{-L})$ before the stretch, and $|t|\ge\kappa/N$.

For a triple with two C on the left, divide its reading by $h b g(y)e^{-y/2}$ and perform this same linear transformation. Uniformly in the cell and the triple the result differs by an arbitrarily small fixed error from
$$
 u_s(v)=(\cos(sv),-\sin(sv)/m),\qquad v=(y-N)/R.
$$
The opposite orientation gives the negative vector. Indeed write the triple as the sum of two differences of $g(x)e^{-zx}$ at the endpoints. Each is the integral of $e^{-zx}g(x)(z-g'(x)/g(x))$ along half a cell up to endpoint errors $O(N^{-6})$. The real amplitude variation and relative length errors are $O(h+N^{-6}/h)$, and the phase error after stretching is $O(|t|h/m)=o(1)$. The real correction $g'/g$ contributes $O(|g'/g|)$ to the real part and at most $C |g'/g|(1+|t|/(b^2 m))$ to the stretched imaginary part. Here $|\sin(t(x-N))|\le m$ for $|s|\le1$, and $|t|/m=1/R$ in that case. By (3) these errors are sufficiently small uniformly.

Every unit vector n satisfies
$$
 \int_{-1}^1 |n\cdot u_s(v)|\,dv\ge c_5>0
$$
independently of nonzero s. The two coordinates are bounded by 1 and their mixed integral is zero. Their squared integrals are $1+\sin(2s)/(2s)$ and $(1-\sin(2s)/(2s))/m^2$, both bounded below by positive constants by continuity and the limits at zero and infinity. This proves the assertion by comparing the first and second absolute moments. The cell midpoint sum with weights $h/R$ has the same lower bound up to a fixed factor since its error is $O(|t|h/m)$.

Allow each triple a fractional coefficient in $[0,1]$ for a moment. In the direction n choose the more favorable group at each cell or use neither. The support function of this compact convex set of attainable readings in the stretched plane is at least a constant times $Dc$, since $K_y h b g(y)e^{-y/2}=(1+o(1))D c h/R$. This holds for **every** n. Separation in the real plane now puts a disk of that radius inside the attainable set. Choose D large enough to contain the transformed target. Invert the transformation. A feasible fractional assignment therefore exists for the *actual* prime triples, even at the smallest frequencies.

In a solution with the fewest strictly fractional variables at most two remain. Otherwise a nonzero real linear dependence among three reading vectors allows a perturbation until a variable hits an endpoint. Delete the remaining fractional triples. By (2) each costs at most $\mathrm{poly}(N)e^{-(1-\eta)N/2}$ in reading error, below half of either tolerance eventually. The integer subset still satisfies (5) and (6). This proves (1).

## 5. A block budget with no fixed numerical targets

Take the [single increasing mixed scan](MixedScan.md) with $M=2^k,\ T=\sqrt M$ and arbitrary $q_k\in[0,1]$. Use the midpoint quantiles of
$$
 q_k(1+e^{-t})^{-1}+(1-q_k)\mathop{\mathrm{clamp}}\nolimits\left(\tfrac12+\tfrac{t}{2T},0,1\right).
$$
The first term assigns mass to bounded frequencies. The second spreads it across a growing interval. Write $\theta_k=q_k+M^{-1/2}$, $P[k]$ for the sum of minimum W prices, and $\mathcal E_k(B_k)$ for the smallest sum of E over *the same selections* subject to preserving all M readings to tolerance and $\sum W\le B_k$. Empty feasibility means infinite price. For sufficiently large k on cubic RH,
$$
 \boxed{\displaystyle
 \mathcal E_k(B_k)\asymp
 \frac{\theta_k}
 {\sqrt{1+\min\{M,\log(B_k/\theta_k)\}}}\quad
 \text{if } B_k\ge C_0 P[k] .}                                       \tag{7}
$$
Here $C_0$ is a sufficiently large fixed constant. The estimate does not cover the narrow range between the least possible bill and that multiple. A sufficient allowance fixed in advance is $B_k\ge C_1(q_k+k^2/\sqrt M)$. The lower estimate also holds with $\log^+$ for any feasible allowance.

**Lower estimate.** At least $c_6\theta_k\sqrt M$ central probes have $|t|\le R_0/\sqrt M$ for a sufficiently large fixed $R_0$. This follows by counting midpoints since the density there is bounded below by a constant times $\theta_k$. Each has $c\gg1$ by the central profile. This gives $P[k]\gg\theta_k$. At least half of those probes individually cost at most $C B_k/(\theta_k\sqrt M)$ by averaging. For these probes $b\asymp1$ and $c\asymp1$, so I can take $A=\max(A_0,C B_k/\theta_k)$ in (1). Their number times the resulting lower bound gives the lower estimate in (7).

**Upper estimate.** Write $p_N=c/(\sqrt N b)$ and $e_N=c^2/(\sqrt N b^2)$. From [the bin proof](MixedScan.md), with $j$ indexing unit frequency intervals,
$$
 \sum_{\mathrm{bin}\ j} p_N\ll
 \frac{\log(3+|j|)}{1+|j|}(q_ke^{-|j|}+M^{-1/2}),\qquad
 \sum_{\mathrm{bin}\ j} e_N\ll
 \frac{\log^2(3+|j|)}{1+j^2}(q_ke^{-|j|}+M^{-1/2}).
$$
For the second use $c\ll\log(3+|t|)$ once. The summed $\sum p_N$ is comparable to $P[k]$, by the lower bound using the derivative in MatchingBudget and the upper construction with constant A. The total loss $O(\sqrt M\epsilon_{\max})$ is negligible compared to $\theta_k$. In particular $P[k]\ll q_k+k^2/\sqrt M$.

Choose $X=B_k/(C_7\theta_k)$, with $C_7$ large and $C_0$ then sufficiently large that $X\ge2$. Apply the construction with $A_N=A_0+X/(1+|j|)$. The W cost is $\ll P[k]+X\theta_k$ by the first bin bound, so the constants can be chosen to fit $B_k$. For $|j|\le\sqrt X$, $1+\log A_N\gg1+\log X$. The second bin bound sums to $O(\theta_k)$. For $|j|>\sqrt X$, its tail is $O(\theta_k\log^2(eX)/\sqrt X)$, which is $O(\theta_k/\sqrt{1+\log X})$. Using (1) gives the upper bound in (7). This allocation prevents a large number of weak, high-frequency probes from exhausting the additional W allowance.

## 6. What survives over infinitely many blocks

* For **unchanged logit sampling**, $q_k=1$, a bounded matching bill per block forces a positive quadratic bill per block whenever feasible. A matching allowance $B_k=\exp(k^p)$ with $p>0$ makes the best quadratic bill of order $k^{-p/2}$ on RH. Hence the quadratic total is finite exactly for $p>2$ on RH. The matching bills are no longer summable in this example.
* With arbitrary $q_k$, there exist literal selections preserving the specified data with **both** $\sum W$ and $\sum E$ finite if and only if the cubic standard RH holds and $\sum q_k<\infty$. On RH use (1) with a fixed large A and the two bin bounds. Necessity follows from [MixedScan](MixedScan.md). Both conclusions concern the same word in each window. A finite number of early windows can simply retain the full record.
* For arbitrary eventual allowances $B_k\ge C_0 P[k]$, summability of the expression in (7) is the exact quadratic series test on RH. Positive tariffs can be inserted term by term. An unbounded or vanishing tariff may change what can be detected off RH.
* Off RH, every large block meets a fixed bounded interval with exponentially large readings. Both W and E there are exponentially large even at unlimited allowance by the derivative test and (4) with $R=N$. This is the detection argument. It does not demonstrate boundedness independently.

For a concrete link to recursion set $q_k=\prod_{i<k}\rho_i$, for ratios $0\le\rho_i\le1$ as in [RecursiveBudget](../RecursiveBudget.lean). The simultaneous series test becomes $\sum_k\prod_{i<k}\rho_i<\infty$ **together with** the cubic standard RH. I choose this schedule for the projection. It is an additional choice. On this choice, for example, successive ratios $((k+1)/(k+2))^p$ give a sharp dividing exponent $p=1$. A single constant label whose effect never decays cannot finance infinitely many full-price observations.

This is a written proof conditional on the stated analytic inputs. In particular it does not establish RH. It gives a budget tradeoff and a test that would detect its failure. The [finite Lean lemmas](../JointPrice.lean) give the prefix identity, a finite dual bound, the cutoff implication and a counting bound. The spline estimates, prime supply, asymptotic limits and their use in the tradeoff are written arguments.
