# A short scan and a prescribed central response

[Matching metric, prime signs and chord construction](MatchingBudget.md) · [One increasing scan](MixedScan.md) · [Joint price for one word](JointPrice.md)

I use the analytic inputs in [MatchingBudget](MatchingBudget.md) for the standard two-dimensional Artin function of the discriminant $-23$ cubic. I derive the prices on cubic RH and an exponential obstruction if it fails. I optimize the two prices **separately** for the same readings. The choice of frequency is part of the construction.

## 1. The schedule and the result

Write $M=2^k$, $k\ge1$. In each block $M\le N<2M$ choose an integer $m$ with $\sqrt M\le m\le M$, a number $M^{-2}\le b\le1$, and an integer pool $K\ge0$. Put $r=m/\sqrt M,\ L=M-m,\ a=1/2$. These choices may vary arbitrarily by block.

Use $D_N(t)$ from [MatchingBudget](MatchingBudget.md), with the signed prime coefficients $1,0,-2$ for cycles, transpositions and splits, excluding 23. For $N=M+j,\ 0\le j<m$, test the frequencies
$$
 t=\ell((j+\alpha)/m),\qquad \ell(u)=\log\frac{u}{1-u}.
$$
Choose the smallest $|D_N(t)|$ in this cell, breaking ties by the smallest offset. Use either of the following trial sets.

* The dense set has $\alpha=1/4+(l+1/2)/(2M)$ for $0\le l<M$.
* The shorter set has $2\lceil\log^2(3+|\ell((j+1/2)/m)|)\rceil$ equally spaced offsets including $1/4$ and $3/4$.

Both choices see only the current window. Minimizing $c+c^2$ gives the same selection as minimizing $c\ge0$. Only the chosen reading is charged. The trial evaluations and obtaining the arithmetic input are extra work.

In the remaining $L$ windows use
$$
 t_N=\frac1N+\sqrt{\frac{6\log(1/b)}{a^2N}} .
$$
Write $c_N=|D_N(t_N)|$ throughout. Let $P$ be the sum of minimum matching prices for subsets of distinct primes of their original signs in their original windows, with complex reading error at most $N^{-3}$ or $e^{-N/3}$. Let $Q$ be the minimum sum of quadratic prices for exact complex reweighting, one position per window and $K$ extra positions pooled across the block. A window with B available positions may use up to B arbitrary complex masses $z_i$ at distinct log addresses $y_i\in[N/2,3N/2]$. Its reading and quadratic price are
$$
 \sum_i z_i e^{-it_Ny_i}=D_N(t_N),\qquad
 E=\sum_{i,j}z_i\overline{z_j}e^{-|y_i-y_j|}.
$$
I minimize the sum of E with no constraint on W for these complex atoms. The scalar b prescribing the central response is independent of the integer number of sites in this definition.

On the cubic RH, uniformly over the allowed choices,
$$
 \boxed{\begin{aligned}
 P&\asymp \frac mM+\frac{bL}{\sqrt M},\\
 Q&\asymp \frac{r^2}{K+r}+\frac rM+
             b^2\left(\frac{L^2}{K+L}+\frac LM\right).
 \end{aligned}}                                                        \tag{1}
$$
The last group is zero if $L=0$, including when $K=0$. There is an online allocation achieving the upper order for $Q$. Its order also holds with complex reweighting at eligible prime positions. Off RH, both prices are at least $\exp(cM)$ in every sufficiently late block for a fixed $c>0$, independently of the pool. Thus each unweighted series of block bills converges exactly when the cubic RH holds and its corresponding right side is summable.

## 2. Why the scan needs a sampling argument

On RH, [MatchingBudget (4)](MatchingBudget.md) gives, for every fixed $A>0$,
$$
 D_N(t)=\sum_\gamma d_\gamma e^{iN(\gamma-t)}
            \mathop{\mathrm{sinc}}\nolimits(a(\gamma-t))^N+O_A(M^{-A}),             \tag{2}
$$
where $d_\gamma=m_\gamma$ off zero and $d_0=m_0+1/2>0$. Here $m_\gamma$ is the zero multiplicity. The fixed-field cubic has $m_0=0$. The estimate is uniform over the scan since $|t|\le\log(4M)$, the same argument as there with a constant enlargement. In a unit bin indexed by integer $h$, nearby ordinates within a fixed distance have total mass $O(\log(3+|h|))$. Their individual profiles are bounded by $C\exp(-cM(t-\gamma)^2)$ on that bounded distance. The remaining sum is exponentially small by reserving two powers for summability.

Write $A_h=\log(3+|h|)$. In cells whose midpoint frequency lies in $[h,h+1)$, all trial frequencies are within a fixed distance of the bin. The derivative $\ell'$ throughout the middle half of the cell is comparable to $e^{|h|}$. This follows from $\ell'(u)=1/[u(1-u)]$ and the factor-of-two bounds on the two distances to the endpoints compared with their midpoint values. A single choice in the middle half of each cell has separation $\gg e^{|h|}/m$ within the bin. Summing one Gaussian gives $O(1+r e^{-|h|})$ by comparison with its integral. Thus, for $p=1,2$, the direct estimate at fixed midpoints is only
$$
 \sum_{\text{bin}} c_N^p\ll A_h^p(1+r e^{-|h|})
$$
apart from negligible remainders. The isolated-sample term 1 cannot simply be dropped when $r$ is bounded. In particular the proof for a full $M$-point sweep does not by itself prove (1) for the unmodified midpoint choice.

For the dense set, the minimum is bounded by the mean over the $M$ trials. These trials over all cells in a bin have separation $\gg e^{|h|}/(mM)$, so the bin bound improves to
$$
 O\!\left(A_h^p(M^{-1}+r e^{-|h|})\right).                            \tag{3}
$$
Only $O(\log M)$ bins occur.

For the shorter set, sufficiently far out in the bins each cell has $\asymp A_h^2$ trials with gap $\gg e^{|h|}/(m A_h^2)$. Delete, for the proof only, trials within $\eta e^{|h|}/(m A_h)$ of any nearby ordinate. Each ordinate eliminates at most $1+C\eta A_h$ trials. A sufficiently small fixed $\eta>0$ leaves a trial in every such cell, since there are $O(A_h)$ nearby ordinates. At one surviving trial per cell, extract half the exponent in each local Gaussian. The minimum is bounded by its value there, so the earlier bin estimate acquires the extra factor
$$
 \exp\left(-\frac{c e^{2|h|}}{r^2 A_h^2}\right)
 \ll\min(1,r A_h e^{-|h|}).
$$
This bounds the bin sum by $O(r A_h^{p+1}e^{-|h|})$, with the fixed remaining bins handled separately. The algorithm never tests proximity to a zero. The short trial count is $O(m)$ over the whole scan since the number of cells in a bin is $O(1+m e^{-|h|})$ and $|h|\ll\log(2m)$.

These estimates give uniformly small scan tails after division by $r$. In the central cells $|j+1/2-m/2|\le r$, all trial choices have $|t|=O(1/\sqrt M)$. There are $\gg r$ such cells and their $c_N$ are bounded below by a positive constant by the isolated central term of (2). Consequently
$$
 \sum_{\rm scan} c_N\asymp r,\qquad \sum_{\rm scan}c_N^2\asymp r.       \tag{4}
$$
For the remaining windows, $Nt_N^2=6\log(1/b)/a^2+o(1)$ and $Nt_N^4=o(1)$ uniformly. Taylor expansion in the central gap gives
$$
 D_N(t_N)=d_0 e^{-iNt_N}\mathop{\mathrm{sinc}}\nolimits(a t_N)^N+O_A(M^{-A}),
 \qquad c_N=(1+o(1))d_0 b.                                           \tag{5}
$$
In particular the error in phase relative to the positive central profile is $o(|t_N|)$, even for the lowest $b$.

## 3. The two bills

For the matching bill write
$\Phi=\sqrt{3/(2\pi)}/a$ and $z_t=1/2+it$. Integration by parts with the common center and [MatchingBudget (5)](MatchingBudget.md) give the lower bound $(c_N-\varepsilon_N)_+/L_N(t_N)$, with $L_N(t)=(1+o(1))\Phi\sqrt N|z_t|$. The two-chord construction and rounding proof there give the matching upper order $O(c_N/L_N)$ at the selected trial. For the scan, neither trial set contains the center of a cell since both have even size and symmetric spacing. When m is even the global midpoint is a cell boundary, also excluded. Thus no trial is zero, $|t|\ll\log M$ and any nonzero central-cell trial has $|t|\gg M^{-2}$ for either trial set. This weaker lower bound than in the full sweep is enough because (2) has arbitrarily high power savings. For $|t|\le R/\sqrt M$ with fixed $R$, the chords at $N\pm5$ bracket the central phase with relative angular errors $o(|t|)$. On the remaining $L$ windows these same chords are asymptotically sharp by (5), since $t_N=o(1)$ and the relative phase error is again $o(|t_N|)$. The two directions have relative arguments $(2\pm5)t_N+o(|t_N|)$. The integer rounding error stays below $e^{-N/3}$ in either case. All these constructions select original primes with no fractional weights left.

Using (4) and the $\gg r$ central hits proves the matching orders in (1). More precisely the remaining-window price is
$$
 P_{\rm rest}=(1+o(1))\frac{4d_0 b L}{\Phi(\sqrt{2M}+\sqrt{M+m})}        \tag{6}
$$
when $L>0$, since $N^{-3}=o(b)$ and the sum of $N^{-1/2}$ has relative error $O(1/M)$ against its integral on $[M+m,2M]$. For $L=0$ it is zero.

For $Q$ the capacity bounds below give cost $\gg c_N^2/\min(b_N,M)$ at bounded frequencies with $b_N\ge1$ positions. Apply this separately to the central hits and to all the remaining $L$ windows. In the first group choose a subset of size $\asymp r$. Its sum of available positions is at most that size plus $K$. Cauchy–Schwarz and the capacity ceiling give both first-group terms of (1) up to constants. The same argument using (5) gives the second group. A lower bound by the maximum of two positive terms also bounds their sum up to a factor of two.

For the upper bound allocate $\lfloor K/2\rfloor$ extras to the scan and the rest to the other windows. An empty group needs no positions. In the scan apply the online rule below with $w=r$. By (4), combining that rule with the one-position bound gives $\sum c_N^2/b_N\ll\min(r,r^2/(K+1))$. Divide the other pool as evenly as possible over its $L$ windows. Their corresponding bound is $O(b^2 L^2/(K+L))$. The uniform-spacing capacity lower bound gives the total energy upper bound by adding $O(M^{-1}\sum c_N^2)$. All allocations can be made online after the current window is read. The prime spacing construction below preserves this order.

Off RH, [Energy (5) and its winning-profile argument](Energy.md) give an open bounded frequency interval with $c_N\gg R^N$ for some $R>1$, uniformly there for all sufficiently late $N$. The prime corrections are bounded there. A fixed smaller interval contains $\gg m$ entire logit cells as $m\to\infty$. Every possible trial choice there pays exponentially by the same matching and capacity lower bounds. This argument does not restrict $b$ or require any response from the remaining windows.

## 4. Sharp matching coefficient for the scan

Under RH put $\theta=m/M$, $u_\gamma=e^\gamma/(1+e^\gamma)$, $v_\gamma=u_\gamma(1-u_\gamma)$, $h_\gamma=1+\theta u_\gamma$. For either trial set the scan part of the matching minimum satisfies
$$
 P_{\rm scan}=
 \frac{1}{\Phi\sqrt M}
 \sum_\gamma\frac{d_\gamma}{|z_\gamma|\sqrt{h_\gamma}}
 \sum_{j\in\mathbb Z}
 \exp\left[
 -\frac{a^2 h_\gamma}{6r^2 v_\gamma^2}
       \left(\left|j+\tfrac12-mu_\gamma\right|+\tfrac14\right)^2
 \right]+o(r/\sqrt M).                                                \tag{7}
$$
In particular when $r\to\infty$,
$$
 P_{\rm scan}=\frac mM\left(
 2\pi\sum_\gamma\frac{d_\gamma v_\gamma}{h_\gamma |z_\gamma|}+o(1)
 \right).                                                             \tag{8}
$$
When $r$ is bounded, replacing the lattice sum by an integral need not be accurate. The grid offset then matters.

To prove (7), fix a finite set of distinct ordinates cut off at a bounded height avoiding ordinates. Near each $\gamma$ keep the cells with $|j+1/2-mu_\gamma|\le Rr$ for fixed $R$. For every trial in these cells,
$$
 \sqrt M(t-\gamma)=\frac{j+\alpha-mu_\gamma}{r v_\gamma}+o(1),
 \qquad N/M=h_\gamma+o(1).
$$
The individual profile in (2) is isolated and its magnitude equals the corresponding Gaussian up to $o(1)$, uniformly in this finite collection. Minimizing it chooses the farthest distance in the middle half of the cell, to within $o(1)$ in the Gaussian value. This is the absolute distance in (7). The short trial set contains the endpoints, and the dense set misses each by $1/(4M)$. Actual matching costs on these cells are asymptotically $c_N/L_N$. At $\gamma=0$ use the central brackets above. For $\gamma\ne0$ the directions can be bracketed with centers $N+O_\gamma(1)$ by [MatchingBudget](MatchingBudget.md), so their moduli reach $(1+o(1))L_N$. The tolerances are negligible on these fixed neighborhoods.

For each fixed compact frequency range the omitted cells cost $o_R(1)r/\sqrt M$ by summing Gaussian tails on a grid of spacing comparable to $1/r$ after rescaling. The tails outside that compact range are uniformly small by (3) or the shorter-set estimate. For the displayed lattice sum, the inner sum is $O(r v_\gamma)$ uniformly, by bounding the nearest term using its distance at least $1/4$ and the remaining terms by a Gaussian integral. Thus its tails also converge uniformly after division by $r$. Increase $R$ and then the compact cutoff. This proves (7). When $r\to\infty$, Riemann summation at each retained ordinate has mesh $1/r$ in the rescaled coordinate, with shift $1/(4r)$ immaterial. The integral is $\sqrt{6\pi}\,v_\gamma/(a\sqrt{h_\gamma})$, giving (8).

## 5. One fixed offset for the whole series

There is a different conclusion if only convergence of the series matters. Fix the numerical schedules $m_k,b_k,K_k$ in advance. Choose one $\alpha$ uniformly on $[1/4,3/4]$ and reuse it in every cell of every block, without minimizing over trials. For **almost every such single offset**, the series criteria following (1) still hold. They also hold after multiplying block bills and the corresponding right sides by any fixed nonnegative tariffs on RH. Off RH the exponential obstruction survives positive tariffs $\omega_k$ with $\log(1/\omega_k)=o(M)$. The exceptional set may depend on the chosen schedules. The result does not specify that the midpoint $1/2$ works.

For the proof, the lower bounds on RH and the off-RH obstruction hold for every offset. On RH treat each Gaussian profile in (2) over $|t-\gamma|\le C$ for fixed sufficiently large $C$, bounding the remaining terms as before. For the sum $X_\gamma(\alpha)$ of one such Gaussian over the scan,
$$
 \mathbb E_\alpha X_\gamma\ll r e^{-|\gamma|},\qquad
 \sup_\alpha X_\gamma\ll 1+r e^{-|\gamma|}.
$$
The mean follows by integrating the middle half-cells in $u$, where $du/dt\ll_C e^{-|\gamma|}$. The supremum follows by spacing. Therefore $\mathbb E\sum_{\rm scan}c_N^p\ll r$ for $p=1,2$, using the local zero count for the square. Moreover, for $S=\sum_{\rm scan}c_N$, Minkowski gives
$$
 \|S\|_{L^3(d\mathbb P)}
 \ll \sum_\gamma d_\gamma
   (r e^{-|\gamma|})^{1/3}(1+r e^{-|\gamma|})^{2/3}+o(1)
 \ll r .
$$
The last bound uses $r\ge1$. Thus the causal rule at $w=r$ also gives the order in (1) in expectation for the quadratic upper bound, by the cubic bound (10) below. For matching, the proxy $\sum c_N/L_N$ has the required expected upper bound. For each fixed $\alpha\ne1/2$, all nonzero central frequencies satisfy $|t_N|\gg_\alpha1/M$. Hence the same chord estimates bound the actual price by a constant times this proxy in every sufficiently late block. Tonelli applied to the nonnegative proxy and quadratic upper bounds proves almost sure convergence whenever the predicted series converge. No independence between blocks is used.

As a stronger sufficient condition for almost sure **block** bounds, suppose
$$
 r\gg\log(k+2)\,[\log\log(k+4)]^2.
$$
For $|\gamma|\le3\log(k+2)$ the direct bin estimate gives $O(r)$ for either scan moment. The expected contribution of the higher bins divided by $r$ is summable in $k$, by the Gaussian mean bound with the local count. Thus almost surely both moments are $O(r)$ in every sufficiently late block. The argument of section 3 gives (1) for those offsets as well.

If $m/\sqrt M\to0$, even the nearest midpoint can miss the central Gaussian by many widths. The $\gg r$ central-hit argument then fails. The uniform claim (1) is restricted to the stated range. These estimates do not control the unprojected record or require that a single selection attain both optima.

## 6. Capacity and the online allocation

Here I use b for an integer site count and L for an interval length only in the capacity calculation. I suppress the window index.

For one reading at t on sorted distinct addresses with gaps $h_i$, the exact cost is $c^2/C$, where
$$
 C=1+\sum_i g(t,h_i),\qquad
 g(t,h)=\frac{\cosh h-\cos(th)}{\sinh h}
       =\frac{1+e^{-2h}-2e^{-h}\cos(th)}{1-e^{-2h}}.           \tag{9}
$$
To see the price directly put $r_i=e^{-h_i}$, $x_1=z_1$ and $x_{i+1}=r_i x_i+z_{i+1}$, using x temporarily for the running prefix. Then
$$
 E=|x_b|^2+\sum_{i<b}(1-r_i^2)|x_i|^2,\qquad
 D=\phi_b x_b+\sum_{i<b}(\phi_i-r_i\phi_{i+1})x_i,
$$
where the phases at the original addresses are $\phi_i=e^{-it\,\mathrm{address}_i}$. The identities telescope and the change of variables is invertible. Rescale each interior prefix by $\sqrt{1-r_i^2}$. In these coordinates C is the squared length of the reading vector. Taking the vector proportional to its conjugate attains the minimum. Every deviation preserving the reading costs exactly its squared distance from that minimizer. The function g extends continuously to gap zero with value zero. Maximizing capacity over the closed ordered simplex therefore gives a minimum price with at most the permitted number of sites, merging repeated points.

At $t=0$ the increments are $\tanh(h_i/2)$. Concavity makes equally spaced addresses optimal, including the two endpoints. On a log interval of length L the exact best capacity with b positions is
$$
 C_1=1,\qquad C_b=1+(b-1)\tanh\frac L{2(b-1)}\quad(b>1).
$$
At general t the bound $g(t,h)\le(1+t^2)\tanh(h/2)$ follows from
$1-\cos(th)\le t^2h^2/2\le t^2(\cosh h-1)$. Thus $C\le1+(1+t^2)L/2$. Refining a uniform mesh attains this supremum in the limit. It is exact for arbitrary finite complex measures if endpoint atoms are allowed. To see this, use the potential $\phi(x)=e^{itx}$ on $[l,u]$. The measure
$$
 \tfrac12\left((1-it)\phi(l)\delta_l+(1+it)\phi(u)\delta_u+
                     (1+t^2)\phi(x)\,dx\right)
$$
has potential $\int e^{-|x-y|}\,d\mu(y)=\phi(x)$ throughout the interval by direct integration. Its reading and energy both equal $1+(1+t^2)L/2$. Cauchy–Schwarz proves the lower bound, and scaling gives equality. Alternatively the finite upper bound extends by weak approximation on the compact interval since both kernels are continuous. For $L=2\log B$ the maximum at zero is $1+\log B$.

For the upper bounds in §3 I only need $C\gg\min(b,N)$ on the log interval of length N. This follows from $g(t,h)\ge\tanh(h/2)$ on an equally spaced set. With prime addresses I use a constant multiple of $\min(b,N)$ sites, rounded down but at least one, in the interior with gaps at least one. The [fixed-field prime count](MatchingBudget.md) puts eligible primes in disjoint neighborhoods of the chosen sites while preserving a fixed positive gap. This argument allows complex reweighting at each of them.

I give the online rule for any list of nonnegative sizes $c_i$. It uses only the previous total, the current size, and an integer budget K for extra positions.

Set $w>0$, $S_i=\sum_{j<i}c_j$, $f_w(S)=S/(w+S)$ and
$$
 b_i=1+\left\lfloor(K+1)\big(f_w(S_i+c_i)-f_w(S_i)\big)\right\rfloor .
$$
In the scan I use $w=r$ and replace K by the number of extras reserved for it. For any data and $S=\sum c_i$,
$$
 \sum_i(b_i-1)\le K,\qquad
 \sum_i\frac{c_i^2}{b_i}
 \le\frac{(w+S)^3-w^3-\sum_i c_i^3}{3(K+1)w}.                \tag{10}
$$
Indeed the fractional offers telescope to less than $K+1$. They are
$(K+1)wc_i/((w+S_i)(w+S_i+c_i))$. Each $b_i$ exceeds its fractional offer. Multiply through and use $3xy(x+y)=(x+y)^3-x^3-y^3$. The trivial bound $\sum c_i^2/b_i\le\sum c_i^2$ handles a small budget. The capacity estimate contributes the additional term $O(M^{-1}\sum c_i^2)$ because $1/\min(b_i,M)\le 1/b_i+1/M$. This proves the two allocation estimates used above. The [capacity](../Capacity.lean) and [online allocation](../OnlineBudget.lean) files check finite algebraic steps. The frequency sampling, arithmetic estimates and limiting formulas are written arguments.
