# One increasing scan with an arbitrary mixture weight

[Matching price and cubic expansion](MatchingBudget.md) · [Joint price](JointPrice.md) · [Short scan](SplitBudget.md)

I keep the arithmetic, the spline with $a=1/2$, the original matching price, and either tolerance $e^{-N/3}$ or $N^{-3}$ of MatchingBudget. Each admissible subset uses distinct primes in its own window, with the original signs $+1$ on C, $-2$ on S. Reuse between different windows is allowed. The following proof uses the analytic inputs of the linked notes. For summable mixture weights the remaining question is to prove a finite total directly from the primes.

## Schedule and theorem

Let $M=2^k,\ M\le N<2M,\ u_N=(N-M+1/2)/M$. Write
$$
 \ell(t)=(1+e^{-t})^{-1},\qquad
 U_T(t)=\min(1,\max(0,1/2+t/(2T))),\qquad
 F(t)=q\ell(t)+(1-q)U_T(t).
$$
Take $T=M^{1/4}$, and choose **any** $q=q_k\in[0,1]$ for each block. Use $t_N=F^{-1}(u_N)$, with the interior inverse for $q=0$. I use one increasing sequence within the block. It requires no integral split of $Mq$ windows, even when $Mq<1$. Denote the sum of the minimum literal selection prices by $P[k]$.

On cubic RH the following asymptotic is uniform in q,
$$
 \boxed{\displaystyle P[k]=q C(q)+o(q)+O(k^2M^{-1/4}),\qquad
 C(q)=2\pi\sum_\gamma
 \frac{|d_\gamma|\,\ell'(\gamma)}
 {(3/2+q(\ell(\gamma)-1/2))\sqrt{1/4+\gamma^2}} .}                       \tag{1}
$$
Here the sum is over distinct ordinates including 0, with $d_\gamma=m_\gamma$ for $\gamma\ne0$ and $d_0=m_0+1/2$ from the cubic prime-square correction. The precise interpretation of the errors is
$$
 |P[k]-q C(q)|\le \delta_k q + C_* k^2 M^{-1/4}
 \quad(\delta_k\to0),
$$
with both error controls independent of q. When $q=0$ this gives an upper bound. It does not promise relative accuracy when the main term is smaller than the error.

Off RH every sufficiently large block costs at least $e^{cM}$, for some fixed $c>0$, uniformly in the chosen weight. Consequently
$$
 \sum_k P[k]<\infty\quad\Longleftrightarrow\quad
 \text{standard cubic RH and }\sum_k q_k<\infty.                       \tag{2}
$$
The same proof works for $M^{1/4}\le T\le\sqrt M$ with error $O(k^2/T)$. In particular the latter endpoint improves the additive error to $O(k^2/\sqrt M)$. All estimates below apply on this entire range.

## Geometry and literal prices

For large M the mixture mass beyond either endpoint $\pm T$ is at most $e^{-T}<1/(2M)$, so every midpoint lies strictly in the interior. There
$$
 f(t)=F'(t)=q\ell'(t)+(1-q)/(2T).
$$
It is bounded above by an absolute constant and below by $c_J/T$ on each fixed compact J for large M. Even M and symmetry give $|t_N|\gg1/M$ at the closest visits to zero. No logistic-tail truncation or lower bound on q is required. In each unit bin $[j,j+1)$ the density is at most $C(qe^{-|j|}+1/T)$. Two sample points in the bin differ by at least the reciprocal of M times this density bound, meaning $1/[CM(qe^{-|j|}+1/T)]$. The estimate remains true for a partly covered edge bin.

I use the derivative price of [MatchingBudget, equation (5)](MatchingBudget.md). In particular $c_N=|D_N(t_N)|$,
$$
 L_N(t)=(1+o(1))\phi_a(0)\sqrt N\,\sqrt{1/4+t^2},\qquad
 \phi_a(0)=\sqrt{3/(2\pi)}/a,\qquad p_N=c_N/L_N(t_N).
$$
The minimum literal price satisfies $P_N\ge p_N-\varepsilon_N/L_N(t_N)$ by integration by parts. The total tolerance loss is $O(\sqrt M\max_N\varepsilon_N)$, negligible in (1). Under RH the estimates used below are
$$
 P_N\ll p_N,\qquad
 P_N\le (1+o(1))p_N
 \quad\text{on } |t_N|\ge\eta \ \text{or } |t_N|\le R/\sqrt M,            \tag{3}
$$
for every fixed $\eta>0,R>0$. The two regions have different proofs. I spell out how the [two chords](MatchingBudget.md) apply to all these frequencies.

* The pointwise expansion on RH is
$$
 D_N(t)=\sum_\gamma d_\gamma H(i(\gamma-t))^N+O_A(M^{-A}),\qquad
 H(z)=e^z\sinh(az)/(az)
$$
for $|t|\le\sqrt M$ and any fixed A. The shifted gamma integral costs only a logarithmic factor in t. The [partial summation for the cubic squares](MatchingBudget.md) costs $O_B((1+|t|)M^{-B})$ for every B, so taking B larger absorbs $\sqrt M$. Thus $c_N\ll\log(3+|t_N|)$ by the unit count.
* At $|t_N|\ge N^{-1/2}$, the two phase brackets at distances $\le\pi/|t_N|$ from the window center N have separation at least $2N^{-1/4}/|t_N|\gg N^{-3/4}$. Chords of log length $N^{-3}$ with endpoint position errors at most $N^{-6}$ remain disjoint and give phase variation $O(N^{-5/2})$. The derivative direction error from the real correction $1/y+w'_N/w_N$ is $O(N^{-1/2})$ in this region. Both errors are $o(N^{-1/4})$. The resulting upper price is $O(p_N)$, with relative upper factor $1+o(1)$ if $|t_N|\ge\eta$ since the offsets are then bounded.
* At $|t_N|\le R/\sqrt M$, the central response is $d_0e^{-iNt_N}\mathop{\mathrm{sinc}}\nolimits(a t_N)^N$ up to an error saving every power of M. Its amplitude is bounded below for each fixed R. The phase error is $o(|t_N|)$ by the midpoint lower bound. The two chords centered at $N\pm5$ bracket this phase with offsets $(2\mp5)t_N+o(|t_N|)$. Their normalized amplitudes are $(1+o(1))L_N(t_N)$. Taking $R\ge1$ covers all probes missed by the preceding construction.
* In both cases the log intervals of radius $N^{-6}$ contain enough C and S primes by the same fixed-field estimate as in [MatchingBudget](MatchingBudget.md). The available aggregate weighted chord lengths are at least $\exp(N/2-O(\sqrt N))N^{-10}$ up to a constant. Representing the target by the two averaged chord directions gives a feasible fractional assignment on disjoint triples. Minimize additive triple cost with two real equality constraints and box constraints. At most two triples at an optimal vertex are fractional. Deleting them costs at most $2L_N(t_N)\max_j p_j^{\rm triple}$ in the reading, where $p_j^{\rm triple}\ll N^{-3}e^{-N/2+O(\sqrt N)}$. Since $L_N(t_N)=O(N)$, this is below $e^{-N/3}$ eventually. The literal W cost is bounded by the additive cost, which does not increase on deletion. This proves (3), including the large-frequency edges.

## Uniform estimates and the leading constant

The bin bound follows without resolving close high zeros. In each bin use the ordinates within distance 2, of total multiplicity $O(\log(3+|j|))$, and bound each absolute profile by $\exp(-c M(t-\gamma)^2)$ there. Distant contributions are exponentially small by retaining two powers for summation. By the spacing estimate the sum over samples of one such Gaussian is at most $C(1+\sqrt M(qe^{-|j|}+1/T))$, by integral comparison on both sides of the peak. Therefore for either $p_N$ or $P_N$ the total over the bin is at most
$$
 C\frac{\log(3+|j|)}{1+|j|}
       (M^{-1/2}+qe^{-|j|}+T^{-1})
$$
plus a negligible term from the uniform expansion. Over all bins beyond a fixed frequency cutoff J this is $q\,o_J(1)+O(k^2/T)$, where $o_J(1)\to0$ as J increases. The constant in the second term is independent of J, T and q.

For a fixed compact frequency range take its endpoints away from ordinates. Choose disjoint fixed neighborhoods about the finitely many retained ordinates there. Contributions on the remaining compact set are negligible. Focus on $|t-\gamma|\le R/\sqrt M$ for one such ordinate, R fixed. Put
$$
 A_q(\gamma)=3/2+q(\ell(\gamma)-1/2),\quad
 b_\gamma=\sqrt{1/4+\gamma^2},\quad v=\sqrt M(t-\gamma).
$$
The midpoint identity $N/M=1+F(t_N)-1/(2M)$ implies
$$
 N/M=A_q(\gamma)+O_{\gamma,R}(T^{-1}+M^{-1/2}).
$$
Uniformly for $|v|\le R$, the price $p_N$ at a sample point is
$$
 \frac{|d_\gamma|}{\phi_a(0)b_\gamma\sqrt{M A_q(\gamma)}}
      e^{-a^2A_q(\gamma)v^2/6}+o_{\gamma,R}(M^{-1/2}).
$$
This uses isolation of a fixed ordinate, the Taylor expansion of sinc and the derivative estimate. For $P_N$ the same formula follows by (3) and the tolerance estimate. The number of these samples is $O_R(1+\sqrt M(q+1/T))$, so the accumulated error is $o_{\gamma,R}(q)+o_{\gamma,R}(1/T)$ uniformly.

For clarity the quadrature error does not require local spacing small relative to the Gaussian width. For any bounded-variation function g the midpoint quantiles satisfy
$$
 \left|\frac1M\sum_N g(t_N)-\int g(t)\,dF(t)\right|\le
      \mathop{\mathrm{Var}}\nolimits(g)/M .
$$
Apply ordinary midpoint quadrature to $g\circ F^{-1}$, using monotonicity of the inverse to bound total variation. The cut-off Gaussian in the preceding display has variation at most 2 independent of q. After multiplying by its prefactor and M the error is $O_{\gamma,R}(M^{-1/2})$. In the integral change variables to v. Replacing the density there by $q\ell'(\gamma)$ costs $O_{\gamma,R}(q/\sqrt M+1/T)$, by bounded derivative of $\ell'$. Thus the leading term for this neighborhood is
$$
 \frac{q |d_\gamma|\ell'(\gamma)}
 {\phi_a(0)b_\gamma\sqrt{A_q(\gamma)}}
 \int_{-R}^R e^{-a^2 A_q(\gamma)v^2/6}\,dv .
$$
The part of the fixed neighborhood beyond R in the scaled coordinate costs $O_\gamma((q+1/T)e^{-cR^2}+M^{-1/2})$ by the same spacing and Gaussian estimates. Enlarging R to infinity gives the summand of $q C(q)$ since $\sqrt{6\pi}/(a\phi_a(0))=2\pi$.

To keep the errors uniform, fix J and then R first. All compact-range remainders $O_{J,R}(1/T)$ are absorbed into $k^2/T$ with coefficient 1 for sufficiently large k depending on J and R. The outer bin term already has an absolute fixed coefficient. The tails of $C(q)$ are uniformly summable by $\ell'(\gamma)\ll e^{-|\gamma|}$ and the local zero count. Thus for every $\epsilon>0$, after J, R and then k are sufficiently large, the error is $\le\epsilon q+C_*k^2/T$ with one common $C_*$. This proves (1), including sequences tending to zero or oscillating between the endpoints.

## Consequences of using one ordered scan

The series defining C is bounded and continuous on $[0,1]$. Its central summand is $(1+2m_0)\pi/3$. Pairing the two ordinates $\pm\gamma$ by conjugation replaces the two reciprocal factors by
$$
 \frac{3}{9/4-q^2(\ell(\gamma)-1/2)^2}.
$$
Thus $C(q)$ increases strictly and is convex on $[0,1]$ in the presence of a noncentral zero. In particular it interpolates between a finite sparse-scan coefficient $C(0)$ and the logit coefficient at 1. The coefficient is specific to the monotone quantile schedule, because visiting an ordinate later in the block changes the factor $N/M$. The mean over the two opposite ordinates does not erase this dependence.

Off RH choose a fixed bounded winning interval from the [explicit formula argument](Energy.md) with a uniform profile gap and winning modulus $>r>1$. The cubic correction is bounded there. Its F-mass is at least $c/T$ uniformly in q for large M, so at least $cM/T-2$ midpoint probes occur inside. For those $c_N\gg r^N$ and $L_N(t_N)\ll\sqrt M$, proving the asserted exponential lower bound. On RH (2) follows from (1) since $C(q)$ is bounded above and away from zero and the additive errors are summable. The proof also permits q to be chosen after inspecting the data, because all estimates are simultaneous over the interval of allowed weights.
