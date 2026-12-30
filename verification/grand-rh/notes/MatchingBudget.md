# A budget for the original cubic matching price

[Joint price](JointPrice.md) · [Mixed scan](MixedScan.md) · [Short scan](SplitBudget.md) · [Number of letters](LetterCost.md)

## The result

I preserve one specified complex value at every integer depth N. Within the original window I may select distinct primes, using each selected sign once. The allowance for error in this value is $N^{-3}$, or even $e^{-N/3}$. Selections can differ between windows. The full record is always a feasible choice. The score charges the unfinished balance of the selected word on the original interval. It does not charge calculating the original target or storing the list of primes.

Fix the standard two-dimensional Artin function for the splitting field of $X^3-X-1$. For primes other than 23 write $\sigma_p=1-\#\mathrm{roots}$, equal to $1,0,-2$. Fix $a=1/2$. Let $w_N$ be the probability density for the sum of N independent uniforms on $[1-a,1+a]$. Use log coordinates $y\in I_N=[N/2,3N/2]$ and set
$$
 f_{N,t}(y)=y\,w_N(y)e^{-(1/2+it)y},\quad
 D_N(t)=\sum_{p\ne23}\sigma_p f_{N,t}(\log p).
$$
The support makes the sum finite. If $J$ is a subset of these primes in the window, write $V_J(y)=\sum_{p\in J,\ \log p\le y}\sigma_p$ and
$$
 W_N(J)=\min_d\int_{I_N}|V_J(y)-d|e^{-y/2}\,dy .
$$
I measure length in the coordinate $2/\sqrt x$ with $x=e^y$, so the unsigned length element is $e^{-y/2}dy$. Each S supplies two negative units. For an integer d place signed mass $-d$ at the left boundary and the amount needed for total balance at the right one. Every matching of positive to negative units must cross each interior cut at least $|V_J(y)-d|$ times. Pairing the ordered positive list with the ordered negative list attains that number, since crossings at a cut cannot occur in both directions in the ordered pairing. Integrating the number of crossings counts the total length. A weighted median of the integer-valued prefix can be chosen integer, so minimizing over real d has the same price as optimizing these boundary masses.

Take $M=2^k,\ k\ge1$, and $M\le N<2M$. Sweep the frequency interval $[-T_k,T_k]$ uniformly, using the midpoints
$$
 u_N=\frac{N-M+1/2}{M},\qquad t_N=T_k(2u_N-1).
$$
Set $P_N$ to the least $W_N(J)$ among the subsets with
$\left|\sum_{p\in J}\sigma_p f_{N,t_N}(\log p)-D_N(t_N)\right|\le\varepsilon_N$.
Write $P[k]=\sum_{M\le N<2M}P_N$.

**The uniform sweep.** For $T_k=k^\beta,\ \beta\ge0$,
$$
 \boxed{\displaystyle
  \sum_{N\ge2}P_N<\infty
  \quad\Longleftrightarrow\quad
  \text{the cubic standard RH holds and }\beta>1 .}             \tag{1}
$$
Both tolerances above work. The criterion also holds if I take the infimum at exact equality for complex atoms, or use exact freely scaled real C and S weights on actual prime positions, with an unrestricted finite prefix of windows. For the last version I allow the full record at small N and at most four weighted sites eventually. An optimum over exact integer selections at zero tolerance is not asserted.

In particular this is a conditional criterion for a finite tail. It gives the cutoff where the proposed budget could work. Proving the finite total for any one such admissible growing sweep would prove the associated RH.

## Bounds that allow other budgets

Suppose $1\le T_k\le k^A$ for a fixed A. On RH, uniformly for these sweeps,
$$
 \frac{(2\pi/3)(1+2m_0)+o(1)}{T_k}\ \le P[k]\ \ll\
           \frac{\log^2(eT_k)}{T_k},                           \tag{2}
$$
where $m_0$ is the central multiplicity. It is zero for this cubic. The positive contribution still present comes from the omitted prime squares. For any nonnegative per-block tariffs $\omega_k$, convergence of $\sum\omega_k/T_k$ is necessary on RH, and convergence of $\sum\omega_k\log^2(eT_k)/T_k$ suffices. With $\omega_k=k^\delta$ and $T_k=k^\beta$ the dividing line on RH is exactly $\beta>1+\delta$. The bounds leave a logarithmic interval for more general schedules.

Off RH and with $T_k\to\infty$, every large block contains $\gg M/T_k$ readings costing at least $\exp(cM)$ for some fixed $c>0$. Tariffs with $\log(1/\omega_k)=o(M)$ and $\omega_k>0$ cannot hide this. In the convergent case of (1), on RH the remaining cost after block K is between constant multiples of $K^{1-\beta}$ and $K^{1-\beta}\log^2(eK)$ for large K. The constants are not numerical certificates of a particular start date.

## Where the positive half comes from

I use the identification with the weight-one cusp form $\eta(z)\eta(23z)$ in [Ng, Example 3.5.6](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55). Its Mellin integral along the positive imaginary axis is strictly positive for real s. Indeed every factor of both eta products is positive there and cuspidality gives convergence at both ends. Thus $m_0=0$. I retain $m_0$ in the constants to show which term comes from the zeros.

Write $\chi(g)=\#\mathop{\mathrm{fix}}\nolimits(g)-1$ for the standard character of $S_3$. The discriminant is $-23$, and away from 23 the action of Frobenius on the three roots gives $\sigma_p=-\chi(g_p)$. A three-cycle C contributes 1, a transposition T contributes 0, and a completely split prime S contributes $-2$. I call C and S the eligible classes. I use the entire order-one completion, reflection and local zero count of the [explicit formula](Energy.md). Here the completion is proportional to $23^{s/2}(2\pi)^{-s}\Gamma(s)L(s)$, and the finite place traces of powers are bounded by 2 because the representation has finite image.

Set $H(z)=e^z\sinh(az)/(az)$, with value 1 at zero. For $M\le N<2M$, every fixed $A,B>0$ and $|t|\le M^B$, I obtain
$$
 D_N(t)=\sum_{\rho}H(\rho-1/2-it)^N+\tfrac12 H(-it)^N+O_{A,B}(M^{-A}). \tag{3}
$$
Zeros of the completion are counted with multiplicity. The full logarithmic derivative reading has a minus sign before the zero sum by the contour calculation in [Energy](Energy.md). Negating that reading gives the required prime signs. I then add back the original standard coefficients of the omitted powers, including all powers of 23.

For the identity, a transposition and a three-cycle respectively, the values of $\chi(g^2)$ are $2,2,-1$. Their mean is $(2+6-2)/6=1$. For each fixed $L>0$, [Thorner and Zaman, Corollary 1.3](https://arxiv.org/pdf/1803.02823#page=3) for this fixed splitting field and partial summation give
$$
 \sum_{p\le x,\ p\ne23}\chi(g_p^2)\log p=x+O_L(x(\log x)^{-L}).
$$
A possible fixed exceptional zero is strictly below one and is absorbed in this error. Integrate against $x^{-1-2it}w_N(2\log x)$. Substitution $y=2\log x$ gives the half in (3). Integration by parts costs $O_L((1+|t|)M^{-L})$, since $\int w_N=1$, $\int |w'_N|\le1/a$ by differencing translates of $w_{N-1}$, and $\log x\asymp M$ on this support. Take $L>A+B+1$. For powers $r\ge3$, extract $e^{-\delta N/2}$ for $0<\delta<1/6$ and sum $\sum_p\sum_{r\ge3}(\log p)p^{-r(1/2-\delta)}$. Powers of the single ramified prime have an exponentially small geometric tail. The gamma term is exponentially small times $O(\log(3+|t|))$.

On cubic RH group distinct ordinates and include zero even when absent. Set $d_0=m_0+1/2$, $d_\gamma=m_\gamma$ otherwise. I get
$$
 D_N(t)=\sum_\gamma d_\gamma e^{iN(\gamma-t)}
           \mathop{\mathrm{sinc}}\nolimits(a(\gamma-t))^N+O_{A,B}(M^{-A}),
 \qquad \mathop{\mathrm{sinc}}\nolimits(v)=\sin(v)/v,\quad \mathop{\mathrm{sinc}}\nolimits(0)=1. \tag{4}
$$
In particular $|D_N(t)|\ll\log(3+|t|)$ by the unit count, retaining two powers of sinc for summation. Off RH, reflection gives some zero with real part greater than $1/2$. Its profile has modulus greater than one near its ordinate. On compact intervals only finitely many profiles can compete above one. Their squared moduli are real analytic and distinct for distinct zeros, since each has a unique maximum at its ordinate and H is strictly increasing on the real axis. Shrinking to a closed interval of positive length away from the finitely many competing ties gives a uniform strict ratio to all other profiles. Retain two powers for the infinitely many small terms. The winner contributes with its full multiplicity, so $|D_N(t)|\gg r^N$ there for some $r>1$ at every sufficiently late N. The bounded square correction cannot remove it.

## The derivative price and the exact complex infimum

I write $c_N=|D_N(t_N)|$. For a finite atomic measure on the log interval I take the same W with complex center for complex masses and real center for real masses. Here $I=I_N$ and V denotes the cumulative mass. The minimizing center exists by continuity and coercivity. Define
$$
 g_{N,t}(y)=e^{y/2} f_{N,t}'(y)
 =e^{-ity}\big((1-(1/2+it)y)w_N(y)+yw_N'(y)\big),
 \qquad L_N(t)=\max_{y\in I}|g_{N,t}(y)|.
$$
For large N the test is continuously differentiable and vanishes at both endpoints. Integration by parts shows
$$
 \left|\int_I f_{N,t}\,dV\right|\le L_N(t)W(V).
$$
For a prescribed complex value d the infimum over finite complex atoms is exactly $|d|/L_N(t)$. Take two opposite atoms at the ends of a short interval about a maximizing point. The ratio of the reading difference to its weighted length tends in modulus to $L_N(t)$. Multiply by the unique complex scale giving d. For $d\ne0$ this is an infimum with no minimizing finite atomic measure for large N. Equality would require $|g_{N,t}|=L_N(t)>0$ on an open interval where the centered prefix is nonzero. On a spline piece the bracket is a complex polynomial. A polynomial of constant modulus there must be constant, but on a nonzero piece the term $-(1/2+it)yw_N$ has strictly highest degree. A zero piece cannot maximize.

## The derivative estimate

Let $\phi_a(x)=\sqrt{3/(2\pi)}\,a^{-1}\exp(-3x^2/(2a^2))$. Then
$$
 \sqrt N\,w_N(N+\sqrt N x)=\phi_a(x)+o(1)
 \quad\hbox{uniformly in real }x,\qquad \|w'_N\|_\infty=O_a(N^{-1}).
$$
Indeed the rescaled centered Fourier transform is $\mathop{\mathrm{sinc}}\nolimits(a\xi/\sqrt N)^N$ with $\mathop{\mathrm{sinc}}\nolimits(v)=\sin(v)/v$. For $|\xi|\le\sqrt N/a$ a Gaussian majorant and Taylor expansion give convergence in $L^1$ to $e^{-a^2\xi^2/6}$. The tail is exponentially small after reserving four powers for integration, including for the integral with one factor $|\xi|$. Fourier inversion and differentiation give the two estimates. In particular $w_N'/w_N=O_{a,C}(N^{-1/2})$ on $|y-N|\le C\sqrt N$ for each fixed C. Since y on the support is $O_a(N)$, the maximum of $yw_N(y)/\sqrt N$ tends to $\phi_a(0)$ by bounding the tails first. Also $\|w_N+yw_N'\|_\infty=O_a(1)$. Hence uniformly in **all** real t,
$$
 L_N(t)=(1+o(1))\,\phi_a(0)\sqrt N\,|1/2+it| .                          \tag{5}
$$

## Brackets from actual prime positions

Assume RH in this construction. I preserve the full complex value, including its phase. A C atom has coefficient $+1$ times a positive real multiplier, an S atom has coefficient $-2$ times a positive real multiplier. The two multipliers may differ. A chord uses equal total mass of opposite signs, hence its cost is at most the mass times $\int_l^r e^{-y/2}dy$ on the interval from l to r. For unit mass at opposite ends the reading divided by that upper cost is
$$
 \pm\frac{\int_l^r e^{-y/2}g_{N,t}(y)dy}{\int_l^r e^{-y/2}dy}.
$$
Either sign can be prescribed by exchanging C and S sites. Every bracket below uses two chords. Their costs add as an upper bound on W. A zero target can be represented by no atoms.

Use nominal chord length $N^{-3}$, centered at the specified log positions. Every endpoint can be perturbed by at most $N^{-6}$ in log coordinates to land on a prime of the required class. In fact throughout $|y-N|\le C\sqrt N+1$, each such endpoint interval of radius $N^{-6}$ contains $\gg_C e^y/N^7$ primes of either prescribed class. This follows by differencing [Thorner and Zaman, Corollary 1.3](https://arxiv.org/pdf/1803.02823#page=3) for the fixed splitting field with a sufficiently large power of the inverse logarithm. The fixed exceptional term, if present, is smaller than the main interval count. This estimate is uniform in the chosen centers. Widths and counts here are asymptotic, with no finite starting point claimed.

Write $z_t=1/2+it$. On this central region the negative derivative direction has the form
$$
 -g_{N,t}(y)=e^{-ity}yw_N(y)(z_t-\epsilon(y)),\qquad
 \epsilon(y)=1/y+w'_N(y)/w_N(y)\in\mathbb R,\quad
 |\epsilon(y)|=O_{a,C}(N^{-1/2}).
$$
Its modulus is bounded below by a fixed positive multiple of $L_N(t)$, and is $(1+o(1))L_N(t)$ for $y-N=o(\sqrt N)$ uniformly there. The change in argument from $z_t$ to $z_t-\epsilon$ is $O_{a,C}(|t|N^{-1/2}/(1+t^2))$, by integrating the derivative of the argument with respect to the real part. The phase factor varies by $O(|t|N^{-3})$ on a chord. I allow $N^{-2}/10\le |t_N|\le\sqrt N$ here. A weighted average of vectors in a narrow sector stays in that sector with modulus at least the minimum modulus times the cosine of its half-angle.

**Away from the central frequency.** For $|t_N|\ge N^{-1/2}$, let $\theta=\arg D_N(t_N)$ and $\delta_N=N^{-1/4}$. Choose two log centers y with
$$
 \arg z_{t_N}-t_N y=\theta\pm\delta_N\pmod {2\pi},
 \qquad |y-N|\le\pi/|t_N|.
$$
They are separated by at least $2\delta_N/|t_N|$, far more than the chord lengths. They stay within $\pi\sqrt N$ of N. The two negative derivative chords bracket the required direction with errors $o(\delta_N)$. Their normalized magnitudes are $\gg_a L_N(t_N)$, and are $(1+o(1))L_N(t_N)$ uniformly if $|t_N|$ is bounded away from zero. Thus two positive multiples give the exact reading with total cost $O_a(c_N/L_N(t_N))$, and with cost at most $(1+o(1))c_N/L_N(t_N)$ in the latter region. To see the cost bound, resolve the target along the two bracketing rays, then project onto the target direction. Each ray contributes at least its modulus times the cosine of the maximum angle error.

**Within the central frequency.** For $|t_N|<N^{-1/2}$ the expansion (4) gives
$$
 D_N(t_N)=d_0 e^{-it_N N}\mathop{\mathrm{sinc}}\nolimits(a t_N)^N+O_A(N^{-A}).
$$
There is a fixed gap to noncentral ordinates near zero and their tail is exponentially small by the unit count. The real main amplitude is bounded below since $d_0\ge1/2$ and $\mathop{\mathrm{sinc}}\nolimits(a t_N)^N$ stays bounded away from zero. The prescribed lower bound on $|t_N|$ is polynomial. Thus the argument error is $o(|t_N|)$. At the two centers $N-5,N+5$, relative to $-t_N N$ the arguments of the negative derivative chords are
$$
 (2+5)t_N+o(|t_N|),\qquad (2-5)t_N+o(|t_N|),
$$
since $\arg z_t=\arctan(2t)$. They bracket on either side for both signs of $t_N$. Both moduli are $(1+o(1))L_N(t_N)$. This gives the asymptotically sharp cost also in the central frequency range.

For any fixed R the same central argument works throughout $|t_N|\le R/\sqrt N$, since the main amplitude stays bounded below by a positive constant depending on R. It also works if $t_N=o(1)$ and the error in the target phase relative to $-Nt_N$ is $o(|t_N|)$. The projection onto the target ray gives a relative upper factor $1+o(1)$ in either case.

## Distinct primes with the original integer signs

The four-site conclusion uses unrestricted weights. I give the corresponding upper bound with a subset of distinct primes and literal multiplicities $+1,-2$, provided exponentially small error in the complex reading is allowed. It can use many more sites. All statements here concern one window at a time. No disjointness across different N is imposed.

For each of the two chords, form many disjoint triples with one S site in the negative endpoint interval and two C sites in the positive endpoint interval. Use distinct primes within and across the triples. There are at least $\exp(N-O(\sqrt N))N^{-7}$ such triples up to a fixed constant for each chord. For triple j let $v_j$ be its complex reading and $p_j$ the sum of the two weighted chord lengths, one from S to each C. The cost of a nonnegative multiple of the triple is at most that multiple times $p_j$, by adding two unit chords. Also
$$
 p_j\asymp e^{-y/2}N^{-3},\qquad |v_j|\le L_N(t_N)p_j ,
$$
where y is the nominal center. The ratio $v_j/p_j$ is a positive weighted average of two normalized chord readings. Hence every direction and lower modulus bound in the preceding construction holds for it and for the average of such ratios over the whole corresponding group.

Use the two group averages as the bracketing vectors and let $s_i\ge0$ be the assigned amounts of cost on group i. Projection onto the target ray gives $\sum_i s_i=O(c_N/L_N(t_N))$, improving to $(1+o(1))c_N/L_N(t_N)$ as an upper bound in the sharp ranges above. For a group of size $J_i$, assign the fractional triple coefficients $x_j=s_i/(J_i p_j)$. This gives the exact target at total additive cost $\sum_i s_i$. All $x_j\le1$ for large N because $J_i p_j\ge \exp(N/2-O(\sqrt N))N^{-10}$ up to a fixed factor, while $c_N=O(\log(3+|t_N|))$ by (4). Thus even the upper bounds of one on the positive multipliers suffice when more sites are available.

Minimize $\sum p_jx_j$ subject to
$$
 0\le x_j\le1,\qquad \sum_j x_jv_j=D_N(t_N).
$$
This is a nonempty compact polytope with two real equality constraints. Choose an optimal vertex. If three variables were strictly fractional, a nonzero real dependence among their three complex vectors would allow small perturbations in both directions preserving the equality and bounds, contradicting extremality. Round the at most two fractional variables down to zero. The additive cost cannot increase. The W cost is bounded by that additive cost, and the reading error is at most
$$
 2L_N(t_N)\max_j p_j \le \exp(-N/2+O(\sqrt N+\log N))< e^{-N/3}
$$
for all sufficiently large N by (5) and the stated range. The retained triples now use the exact original integer signs. Each retained triple balances on its own, so no artificial endpoint mass is needed.


## Summing the uniform sweep

Integration by parts now gives $P_N\ge(c_N-\varepsilon_N)_+/L_N(t_N)$. On RH, the chord and rounding construction gives $P_N\ll c_N/L_N(t_N)$ throughout this sweep because even M implies $|t_N|\ge T_k/M$ and $T_k\le k^A$. The same upper bound holds for exact freely scaled real signs using at most four sites.

For the lower bound use only the samples with $|t_N|\le R/\sqrt M$ for fixed R. The center is isolated. Its contribution has magnitude $d_0|\mathop{\mathrm{sinc}}\nolimits(at_N)|^N$ up to an error smaller than any chosen power of M. Here $N/M\to3/2$ and the mesh of $v=\sqrt M t_N$ is $2T_k/\sqrt M$. Multiply by $T_k$, pass to the Riemann integral and then increase R. The resulting central contribution is
$$
 \frac{d_0}{2\sqrt{3/2}\,(\sqrt{3/(2\pi)}/a)(1/2)}
   \int_{\mathbb R}e^{-a^2 v^2/4}\,dv
     =\frac{2\pi}{3}(1+2m_0).
$$
The total loss from the tolerances is $O(\sqrt M\,\max\varepsilon_N)=o(1/T_k)$.

For the upper bound, group t in unit bins indexed by integers j. Only $O(\log(3+|j|))$ ordinates with multiplicity are within distance 2 of a bin. Each contributes at most a Gaussian in $\sqrt M(t-\gamma)$ up to a constant, with the distant tail geometrically small by reserving two powers for summation. The sum of one Gaussian over a grid of spacing $2T_k/M$ is $O(1+\sqrt M/T_k)$. Dividing by $L_N(t_N)\gg\sqrt M(1+|j|)$ and summing bins gives
$$
 \sum_N c_N/L_N(t_N)\ll
 \left(\frac1{\sqrt M}+\frac1{T_k}\right)
       \sum_{|j|\le T_k+1}\frac{\log(3+|j|)}{1+|j|}
 \ll \frac{\log^2(eT_k)}{T_k}.
$$
The sums here are over one block. No uniform separation of high zeros is assumed.

Off RH the argument following (4) supplies a bounded open interval on which some profile dominates with modulus strictly above one. Removing powers gives only a bounded change there. For $T_k\to\infty$ each sufficiently large grid enters this interval at least a constant times $M/T_k$ times. The lower bound proves divergence, even with the error tolerance. Equation (2) and the ordinary series test prove (1) for $\beta>0$.

For $\beta=0$ the grid stays in $[-1,1]$. If any displaced profile exceeds one inside that range there is again an open winning interval. Otherwise, at zero all noncentral profiles have modulus strictly less than one. To check this, for real $|x|\le1/2$ write
$$
 |H(x+ir)|^2=e^{2x}\frac{\sinh^2(ax)+\sin^2(ar)}{(ax)^2+(ar)^2}.
$$
For $0<|ar|<\pi$ this decreases strictly with $|ar|$. With $v=|ar|$ and $s=ax$, the sign of the derivative is that of $(s^2+v^2)\sin(2v)-2v(\sinh^2s+\sin^2v)$. Use $\sin(2v)\le2v$, $\sinh^2s\ge s^2$ and strict decrease of $\sin v/v$ on this interval. For $|ar|\ge\pi$ the modulus is at most $e^{1/2}\cosh(1/2)/\pi<1$. A noncentral equality at zero would therefore give a larger value nearby, and a positive real displacement at zero already exceeds one there. Decay in height and local finiteness give a uniform gap to the other terms near zero. The central lower bound follows again without assuming RH. This settles the endpoint.

## What it costs to retain the full signed count

The [mixed scan](MixedScan.md) at weight one has a limiting matching price at least $\pi/3$ per block on RH, even with the same cubic data. The uniform sweep changes how often I pay for a nearly resonant direction. Requiring the same signed prefix on every cut would leave W unchanged. I give the comparison here for the full prime word on RH.

Let $Y=N/2,\ B=e^Y$, and $D(x)=\sum_{p\le x,\ p\ne23}\sigma_p$. The full price is
$$
 W(B)=\min_c\int_B^{B^3}|D(x)-c|x^{-3/2}dx.
$$
Adding the constant for earlier primes does not affect the minimum. Put $a_0=\log 2$, $R(y)=ye^{-y/2}D(e^y)$ and $P(y)=e^{-y}\int_{[2,e^y]}\sqrt{x}\log x\,dD(x)$. The full standard trace version of P has bounded squared integral on every unit interval by the [local mean-square bound](Nested.md). Passing to the negative prime trace costs $O(1)$ pointwise in the omitted terms since
$$
 e^{-y/2}\sum_{2\le r\le y/\log 2}\sum_{p\le e^{y/r}}\log p=O(1)
$$
by Chebyshev's bound, with the ramified prime also bounded separately. Partial summation gives
$$
 R(y)=P(y)+\int_{a_0}^y e^{-(y-v)/2}(y/v)(1/2+1/v)P(v)\,dv.
$$
The kernel is bounded by a constant times $(1+y-v)e^{-(y-v)/2}$. Summing unit intervals shows the same local norm bound for R. Taking $c=0$ gives $W(B)\le\int_Y^{3Y}|R(y)|dy/y=O(1)$.

I give a direct check of the constant, without assuming that distinct ordinates are linearly independent. Choose $g\ge0$ smooth of integral 1 with compact support in $(1,3)$ and use $w(y)=g(y/Y)/Y$ at frequency zero. The same compact explicit formula gives $-m_0+o(1)$ for the full standard trace, where $m_0$ is the central multiplicity. The transform of every noncentral zero decays faster than any power of $Y|\gamma|$ by integration by parts. The unit zero count permits summation. Gamma terms decay by shifting a fixed distance into the negative half-plane in the transform argument.

The mean of $\chi(g_p^2)$ is $(2+3\cdot2-2)/6=1$. [Chebotarev](https://arxiv.org/pdf/1803.02823#page=1) and partial summation imply
$$
 \sum_p\chi(g_p^2)\frac{\log p}{p}\,\frac{g(2\log p/Y)}Y
 \longrightarrow\frac12\int_1^3g(u)\,du=\frac12.
$$
The factor $1/2$ comes from the doubled log coordinate. Higher powers contribute $o(1)$. After deleting all higher powers and reversing the sign I obtain $m_0+1/2+o(1)$. Here $f(x)=\log x\,x^{-1/2}g(\log x/Y)/Y$. Integration by parts bounds the reading by $W(B)\sup x^{3/2}|f'(x)|$, and $\sup x^{3/2}|f'(x)|\le \frac12\sup|u g(u)|+O_g(1/Y)$. Take g proportional to a smooth cutoff times $1/u$, and then enlarge the cutoff to the whole open interval. The limiting value of $\sup|ug(u)|$ is $1/\log 3$. Thus
$$
 \liminf W(B)\ge(1+2m_0)\log 3 .
$$
The projected price can therefore be a vanishing fraction of the full price even though [the number of prime letters](LetterCost.md) can be exponentially large. The asymptotic arguments here are written proofs.
