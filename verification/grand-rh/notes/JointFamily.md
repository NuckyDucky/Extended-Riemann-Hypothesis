# One cylinder for a catalogue of logarithmic derivatives

[Single channel](Energy.md) · [Δ tower](Tower.md) · [Nested estimate, §3](Nested.md) · [Finite dual estimate](../JointPrice.lean)

I use one set of log addresses, gaps and spline values for every member. The arithmetic still has to control the complex prefixes. Here is a finite-per-stage test with an exact limiting exponent, even for unrelated degrees. There is also a way to use **one scalar prefix with coefficients fixed in advance**, with a quantitative qualification about the choice of coefficients.

I use the written analytic proofs below and in the linked appendices. The Lean files [Energy](../Energy.lean) and [Tower](../Tower.lean) cover the finite prefix identity and the character kernel. The uniform family estimate and deterministic construction are proved here on paper.

## Inputs and normalization

Use a nonempty finite or countable list indexed by positive integers j, with finite stage sets of distinct indices $F_N$ containing each fixed index eventually at every stage. Use the hypotheses of [Nested, §3](Nested.md) separately on each unitary cuspidal standard function over a number field, including its pole convention. One may instead assume directly the local estimate (1) below and the individual growth theorem of [Energy](Energy.md). Finite products with no pole-zero cancellations in the target strip can be handled by adding the component measures and their size bounds.

Group equal integer norms before measuring a channel. With rank d, rational degree $D_j=d[K:\mathbb Q]$, conductor Q including the discriminant, and real gamma factors with shifts $\mu_\ell$, put

$$
 c_j(n)=\sum_{q_v^r=n}(\log q_v)\sum_{i=1}^d\alpha_{v,i}^r,\qquad
 M_j=\log Q+\sum_\ell\log(10+|\mu_\ell|)+40D_j .
$$

Each inner sum uses that member's local data including ramification. On $y\ge0$ set

$$
 \nu_j=\sum_{n\ge2}\frac{c_j(n)}{\sqrt n}\delta_{\log n}
        -\sum_{\beta\ {\rm pole}}r_\beta e^{(\beta-1/2)y}dy,\qquad
 P_j(y)=\int_{[0,y]} e^{v-y}\,d\nu_j(v).
$$

Use both completed poles when present. Relative to Nested this adds to P a convolution of $e^{-y}$ with a density of modulus $e^{-y/2}$, bounded by 2. Thus for $b_j=\sup_\rho|\Re\rho-1/2|$ and $B=\sup_j b_j$, Nested (7) yields

$$
 \sup_{m\in\mathbb Z_{\ge0}}\int_m^{m+1}|e^{-b_j y}P_j(y)|^2dy
      \ll M_j^2. \tag{1}
$$

I require one common implied constant in (1). Upper bounds derived from it are uniform. The starting scale in a lower bound from a particular zero can depend on its member. This use of the nested estimate avoids requiring a common positive lower bound for $1/2+\Re\mu_\ell$.

Write $w_N$ for the N-fold uniform spline on steps $[1/2,3/2]$, $H(b)=\int_{1/2}^{3/2}e^{bv}dv$. Let $Z_{j,N}=\widehat{w_N\nu_j}/M_j$ in $L^2(dt/(\pi(1+t^2)))$. Equivalently use $\sqrt2 P_{w_N\nu_j}/M_j$ in ordinary $L^2(dy)$ by Energy (4). This convention includes the terminal tail. For pole-free data the unnormalized prefix at k is $\sum_{n\le k}\sqrt n\,c_j(n)w_N(\log n)$, with weights $k^{-2}-(k+1)^{-2}$.

## Uniform upper estimate and exact exponent

For all sufficiently large N, uniformly in j,

$$
 \|Z_{j,N}\|\ll N^{-1/4}H(b_j)^N. \tag{2}
$$

To see this, take $b=b_j\in[0,1/2]$, $f=e^{by}w_1/H(b)$ and $g=f^{*N}=e^{by}w_N/H(b)^N$. The tilted one-step density has uniformly bounded variation. Its characteristic function has modulus at most $e^{-cu^2}$ near zero by uniformly positive variance and bounded support, is bounded away from one on compact annuli by continuity and interval support, and is $O(1/|u|)$ at infinity by integration by parts. Fourier inversion gives $\|g\|_\infty\ll N^{-1/2}$. Also $\|g'\|_1\ll1,\ \|g''\|_1\ll1,\ \|g'\|_\infty\ll N^{-1/2}$ by putting each derivative on a separate factor as a finite measure and using the same supremum estimate on the remainder.

For $h=g,g'$, summing unit-interval suprema of $|h|^2$ costs at most $\|h\|_\infty(\|h\|_1+\|h'\|_1)\ll N^{-1/2}$ by absolute continuity. With $X=e^{-by}P_j$, (1) gives $\|hX\|_2\ll M_jN^{-1/4}$. Since $d\nu_j=dP_j+P_j\,dy$ in distributions after extending by zero to negative y, integration by parts gives $P_{w_N\nu_j}=w_NP_j-K*(w_N'P_j)$. Substituting $g,X$ gives exactly

$$
 H(b)^{-N}P_{w_N\nu_j}=gX-K*((g'-bg)X),\qquad
 K(y)=e^{-y}\mathbf1_{y\ge0}.
$$

The convolution costs at most one in $L^2$, proving (2).

Take any of the following scores, expressed as norms rather than squared energies,

$$
 S_N=\max_{j\in F_N}\|Z_{j,N}\|,\qquad
 T_N=\left(\sum_{j\in F_N}4^{-j}\|Z_{j,N}\|^2\right)^{1/2},\qquad
 R_N=\left\|\sum_{j\in F_N}2^{-j}u_j Z_{j,N}\right\|.
$$

Empty stages score zero. For S and T, and for R with the choices specified below,

$$
 \lim_{N\to\infty}N^{-1}\log(1+\mathrm{score}_N)=\log H(B). \tag{3}
$$

Indeed (2) bounds each score by $O(N^{-1/4}H(B)^N)$ when $|u_j|\le2$. Each fixed member eventually contributes to S and T with a fixed positive norm factor. Energy (2) gives the individual lower exponent at every sufficiently late stage, so taking the supremum proves (3) even if B is unattained. When $B=0$, nonnegativity suffices for the lower rate and (2) gives convergence to zero. Thus being below any fixed positive threshold arbitrarily late is equivalent to $B=0$. This is the open-strip assertion when boundary zeros are excluded, as for the stated standard inputs. No rate for the first detecting stage follows.

## One fixed scalar mixture

Choose independent $u_j$ uniformly on $[1,2]$ once for the whole sequence of stages. Fix the catalogue and schedule independently of this choice. For a nonzero channel in a stage, condition on all coefficients except its own. Project the mixed vector onto its unit direction using the real part of the inner product. This scalar has slope $2^{-j}\|Z_{j,N}\|$ in $u_j$. Consequently

$$
 \Pr\{ R_N<\epsilon\,2^{-j}\|Z_{j,N}\|\}\le 2\epsilon .
$$

For a zero channel the strict event is empty. With $\epsilon=\delta 2^{-j}/(2N^2)$, the union over every j and $N\ge2$ has probability at most $\delta$, since $\sum_{N\ge2}N^{-2}<1$. Outside this event, simultaneously,

$$
 R_N\ge \frac{\delta}{2N^2}4^{-j}\|Z_{j,N}\|
             \quad(j\in F_N,\ N\ge2). \tag{4}
$$

Letting $\delta\downarrow0$ gives almost surely some positive constant for all these inequalities. The polynomial loss preserves (3). This is an existence and probability guarantee for the given catalogue. It does not certify any particular deterministic seed. It requires no independence between primes, zero sets or stages. A finite-stage version can use a grid of L equally spaced coefficients, at an extra failure probability at most $|F_N|/L$ by counting points in each interval.

An explicit deterministic alternative lets signs vary by stage. Starting with zero, add $2^{-j}Z_{j,N}$ with the sign making its real inner product with the accumulated vector nonnegative. Each step increases the squared norm by at least $4^{-j}\|Z_{j,N}\|^2$, so $R_N\ge T_N$. This needs the individual vectors or equivalent inner products. Another scalar option for a fixed finite list is the positive product argument of Energy, since coincident zero multiplicities add after pole correction. Its finite-profile separation proof need not be uniform along a growing catalogue.

## Choosing fixed coefficients by conditional averaging

The following written construction removes the seed choice and improves the dependence on j. Fix the entire schedule and catalogue first. Put

$$
 A_N=\max_{j\in F_N}2^{-j}\|Z_{j,N}\|,\qquad
 \epsilon_N=\frac1{32N^2},\qquad N\ge2,
$$

with empty maximum zero. There is one sequence $u_j\in[1,2]$ such that

$$
 R_N+s_N\ge\epsilon_N A_N\qquad\text{at every stage }N\ge2. \tag{5}
$$

One can use $s_N=0$ for mathematical existence or $s_N=2^{-N}$ for an effective version under the input assumptions below. Either implies (3) by testing a fixed j and then taking the supremum of the individual rates.

When $A_N>0$, condition as above on all but a maximizing index, chosen independently of u. The event $R_N<2\epsilon_N A_N$ has probability at most $4\epsilon_N$. Define

$$
 p_N(u)=2\left[1-\frac{R_N+s_N}{2\epsilon_N A_N}\right]_+,\qquad
 W=\sum_{N\ge2}p_N,
$$

setting $p_N=0$ for $A_N=0$. Each penalty is continuous in finitely many coefficients, is at least one on a violation of (5), and has expectation at most $8\epsilon_N$. Hence $\mathbb E W<1/4$. Using only a maximizing channel avoids a union bound over j.

Start with every interval $[1,2]$. In successive rounds $r=1,2,\ldots$, bisect the intervals for indices 1 through r in order, skipping absent indices. At each cut keep the half with smaller conditional mean of W, choosing the left half on ties. The parent mean is the average of the two child means. Every interval shrinks to a point. For any finite partial sum of W, continuity on its finite box implies its conditional means tend to its value at this limiting sequence. Each such value is at most $1/4$ by nonnegativity and the bound on the total means. Taking increasing partial sums proves (5). This does not require continuity of W.

**Effective version.** Assume the finite lists and their Gram matrices are uniformly computable to arbitrary certified precision, with indices enumerated consecutively and the catalogue length known if finite. Use positive slack $s_N=2^{-N}$. In the penalty replace the denominator by $\max(2\epsilon_N A_N,s_N)$, which gives exactly the same penalty, including at zero. Thus neither equality tests nor a positive lower bound on a nonzero channel are needed. Finite conditional integrals are computable by box quadrature. Indeed $R_N$ comes from the Gram quadratic form and is Lipschitz in the maximum coordinate distance with constant
$L_N=\sum_{j\in F_N}2^{-j}\|Z_{j,N}\|$.
Use any certified upper bound on $2L_N/s_N$ for the penalty's Lipschitz constant.

At the kth cut, each candidate box has original probability $2^{-k}$, so the conditional mean omitted beyond stage J is at most $2^k/(4J)$ by the unconditional tail bound. Take J large enough and compute both means to absolute error $\eta_k=2^{-k-4}$, including this tail. Keeping the smaller approximation with a fixed tie rule increases the true mean over the parent by at most $2\eta_k$. These increases sum to $1/8$, leaving every limiting partial sum below one. The nested boxes now compute the fixed coefficients. To evaluate a stage with rounded coefficients of maximum error h, the norm error is at most $h L_N$. Choosing $h\le 2^{-N}/(1+\overline L_N)$ with a certified upper bound $\overline L_N\ge L_N$ costs at most one additional $2^{-N}$ of slack and preserves (3).

This is a deterministic choice tailored to the data. It may require many future stages to choose one bit. No efficient enumeration of all automorphic forms, online allocation rule or unconditional prime bound follows.

## Which prices can be shared

* **Geometry.** One pass over the union of integer addresses shares the spline, phase, gaps and terminal weight. Componentwise addition and a squared Hilbert norm give the direct sum. Equivalently insert the Gram kernel $\sum_{j\in F_N}4^{-j}c_j(m)\overline{c_j(n)}/M_j^2$ in the pole-free pair sum with factor $\sqrt{mn}w_N(\log m)w_N(\log n)/\max(m,n)^2$. With poles use the corrected measures throughout. The Δ tower's closed rational kernel saves arithmetic because its characters share one trace recurrence. An arbitrary list supplies no such recurrence.
* **Observation.** For vector measure $\mu=(2^{-j}w_N\nu_j/M_j)_j$, a common scalar test $\psi\in C_c^1(\mathbb R)$ gives $\|\int\psi\,d\mu\|^2\le T_N^2\int(|\psi|^2+|\psi'|^2)/2$ by writing $\int\psi\,d\mu=\int(\psi-\psi')P_\mu\,dy$ and applying Cauchy–Schwarz. Indeed $\int|\psi-\psi'|^2=\int(|\psi|^2+|\psi'|^2)$ and $2\int\|P_\mu\|^2=T_N^2$. A single scalar sum of different channel tests instead pays the sum of squared test norms with reciprocal coordinate weights when testing unnormalized measures. The maximum S avoids a cardinality loss for testing a single member. Recovering j from T costs up to $2^j M_j$ in unnormalized norm.
* **Matching.** For discrete vector increments $a_n$, put $V(y)=\sum_{\log n\le y}a_n$. An absolutely continuous endpoint-vanishing common test $h$ on I gives $\|\sum a_n h(\log n)\|\le\mathop{\mathrm{ess\,sup}}_I e^{y/2}|h'(y)|\inf_s\int_I e^{-y/2}\|V-s\|dy$ by summation by parts, assuming the sites lie in I. This shares the derivative factor. The infimum of the vector integral is at least the Euclidean norm of the separately minimized coordinate costs by the triangle inequality for integrals, and at most their sum by independent centering. Disjoint narrow pulses can incur the sum. If a common subset of primes is required, separate optimizers do not furnish it. An upper bound for matching distinct primes requires a separate arithmetic supply estimate.
* **Compression.** A fixed signed difference of duplicate channels vanishes identically. In general a matrix acting on weighted channel labels controls the whole direct sum from below for arbitrary vectors exactly when its minimum gain on the label unit sphere is positive, by testing collinear vectors and integrating the pointwise bound. Even a positive scalar row has a nullspace in dimension two. Equation (4) instead protects a specified countable collection of stage inputs. A single mixture reduces prefix storage but still needs the mixed coefficients and all pole corrections. It gives no new arithmetic bound.

For the class covered by the finite exhaustions in [Nested, §4](Nested.md), list representatives up to vertical twist since the horizontal displacements are unchanged. This is a mathematical exhaustion, with no claim of effective enumeration. A countable weighted sum alone says nothing about omitted functions. The outstanding arithmetic input is a cofinal upper bound for one of these scores with the stated safeguards. The comparison itself supplies no such bound.
