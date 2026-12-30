# What I recover from two windows

The same zero can leave a different reading after a translation or a change of scale. I separate those operations from multiplying the measured vectors. My input is the prime-power measure in [Nested](Nested.md). At first I subtract only the right pole, exactly as in that appendix.

## 1. A zero has a translation coordinate

Let $d\nu$ be the grouped prime-power measure with the right pole subtracted as in [Nested](Nested.md), $w_N$ the density of N uniforms on $[1/2,3/2]$, and $H(z)=\int_{1/2}^{3/2}e^{zv}dv$. Measure

$$
 W_N(t,h)=\int w_N(v-h)e^{-itv}\,d\nu(v).
$$

This uses finite arithmetic data. The pole correction for large N is $-\delta e^{hz_0}H(z_0)^N$, $z_0=1/2+i(\tau-t)$. The frequency factor uses the same origin in both windows.

Put $z_\rho=\rho-1/2-it$. For each fixed standard cuspidal member and h in a bounded interval,

$$
 W_N(t,h)=-\sum_\rho m_\rho e^{h z_\rho}H(z_\rho)^N
             + O_\pi(e^{-cN}\log(3+|t|)),                                 \tag{1}
$$

where the sum is over distinct completed zeros. This is the [explicit formula](Energy.md) applied to a translate. The transform gains the factor $e^{hz}$. Equivalently insert the signed list of [Nested.md, §3](Nested.md) in the Laplace formula there, on strictly positive support. Each gamma progression contributes $O(e^{-cN})$ since every $1/2+\Re\mu_l>0$. A possible left pole also decays. For h bounded below but arbitrarily positive the same error bound holds uniformly since translation to the right only decreases those remainders. At each individual zero the change in coordinate between positions a and b is exactly $e^{(b-a)z_\rho}$. Successive changes telescope.

## 2. The integer filter acts without erasing the zero

Let $S f(h)=f(h+\eta)$, $0<\eta\le1/2$, and set

$$
 B_i=9\cdot4^i,\quad P_J(X)=\prod_{i=1}^{J}\frac{B_i-X}{B_i-1},
 \qquad F_N(t,h)=P_J(S)W_N(t,h).
$$

The filter fixes constants and kills geometric progressions with ratios equal to the listed roots. In general a sequence of the form $a z^k$ is multiplied by the value of the filter at z.

For $|z|\le2$, every finite J satisfies

$$
 |P_J(z)-1|\le4/31,\qquad 27/31\le|P_J(z)|\le35/31.                     \tag{2}
$$

Indeed $\sum_{i\ge1}3/(B_i-1)\le4/35$. The product of $1+u_i$ differs from one by at most $s/(1-s)$ if $\sum |u_i|\le s<1$. The same bound applies to the norm of $P_J-1$ given by the absolute coefficient sum weighted by $2^k$, by submultiplicativity. [Stitch.lean](../Stitch.lean) proves the scalar estimate, the geometric response, annihilation, translation and linearity.

In (1) the multiplier at a zero is $e^{\eta z_\rho}$, of modulus at most $e^{1/4}<2$. The filtered signal therefore has the same expansion with each zero term multiplied by $P_J(e^{\eta z_\rho})$. The error is still exponentially small by the coefficient sum bound. In particular J can depend on N. This uniformity does **not** assert that the original prime data actually contain errors of the erased type.

## 3. Two windows identify one dominant zero

Suppose one completed zero has $|H(z_\rho)|>1$ and strictly exceeds all the others at a given t. On a small closed neighborhood the ratio of all other moduli to the largest one is bounded by some $r<1$. Only finitely many can be close because $H(x+iy)=O((1+|y|)^{-1})$ for $|x|\le1/2$. Keeping two powers of H for summation in (1), and using (2), gives

$$
 \frac{F_N(t,1/2)}{F_N(t,0)}=e^{z_\rho/2}+O(r_1^N),\qquad
 \rho=\frac12+it+2\mathop{\mathrm{Log}}\nolimits\frac{F_N(t,1/2)}{F_N(t,0)}
                +O(r_1^N)                                               \tag{3}
$$

for some $r_1<1$, uniformly in J. There is no phase ambiguity here. From the two endpoints of the integral,
$|H(x+iy)|\le(e^{3/4}+e^{1/4})/|y|$ for $y\ne0$. Thus $|H|>1$ forces $|y|/2<1.71<\pi$. Multiplicity cancels in the ratio. Any bounded change of endpoint can now be reconstructed with exponentially small relative error for the dominant signal. Repeated fresh errors can accumulate. This statement only controls reconstruction directly from the original observations.

**A one-sided test.** Fix any sequence of filter depths and form

$$
 G_N(t)=|F_N(t,1/2)|^2-|F_N(t,0)|^2 .
$$

For a single member with the analytic inputs of (1), I obtain this RH criterion

$$
                 \forall t\in\mathbb Q,\quad G_N(t)\le1
                  \text{ for arbitrarily large }N.                      \tag{4}
$$

On RH every zero with ordinate different from t has $|H|<1$, uniformly below one at fixed t by discreteness and decay. A zero at t has $z_\rho=0$ and therefore contributes equally to both readings. Thus $G_N(t)\to0$ exponentially for each fixed t, with constants depending on t. Conversely a right-hand zero has $H(x)>1$ at its own ordinate. Near there only finitely many distinct profiles can compete above a fixed threshold greater than one. Their squared moduli are real analytic and distinct since each has a unique peak whose location and height determine the zero. Avoid their ties. On an open subinterval one zero dominates, and $G_N/|F_N(t,0)|^2\to e^{\Re\rho-1/2}-1>0$. Every rational in that interval gives exponential growth. Reflection treats a left-hand failure. This proves (4) without a common starting N for every t. Establishing its upper bound from arithmetic remains open.

## 4. A signed difference for the whole Δ tower

There is a finite prime-pair test avoiding the need to scan t. In the [Δ kernel](Tower.md) replace $w_N(v)$ by

$$
 f_{N,J}(v)=\sum_{l=0}^J [X^l]P_J(X)
       \big(w_N(v-l\eta-1/2)-w_N(v-l\eta)\big).
$$

Let $U_{N,J}$ be the resulting nonnegative prime-pair score. This is a difference of readings **before** squaring. For every sequence $J=J(N)$ of finite depths the written argument gives

$$
 \begin{split}
 \text{simultaneous RH for the positive powers of Δ}
   &\ \Longrightarrow\ U_{N,J}\ll N^{-3/2},\\
 \text{failure in any one power}
   &\ \Longrightarrow\ U_{N,J}\ge e^{cN}\quad\text{eventually for some }c>0 .
 \end{split}                                                            \tag{5}
$$

The constant in the first line is independent of J. The bound for the original undifferenced energy on RH was $O(N^{-1/2})$. The extra factor $1/N$ concerns a changed statistic. It is conditional on the zero locations.

For the full powers, (1) gains the factor
$P_J(e^{\eta z})(e^{z/2}-1)$. On the line the last factor vanishes at the center of each peak. In the Cauchy–Schwarz argument of [Tower.md](Tower.md), the integral at ordinate $\gamma$ now has the additional weight $\ll\min(1,|t-\gamma|^2)$. The Gaussian integral over $|t-\gamma|\le1$ is $O(N^{-3/2})$, and outside that interval the remaining powers of the sinc decay geometrically after reserving an integrable tail. Concretely, put two absolute powers of sinc in the first factor of Cauchy–Schwarz, bounded by $O(d\log(3+d+|t|))$ by the unit counts. Integrate the other factor, retaining four further powers for the tails to handle the Cauchy weight and logarithm. Each ordinate costs at most $O(dN^{-3/2}\log(3+d+|\gamma|)/(1+\gamma^2))$. A second unit count gives $O(d^2\log^2(3+d)N^{-3/2})$ for degree $d=j+1$. This is summable over j with weights $2^{-j}$.

For squares let $g=w_N(\cdot-1/2)-w_N$. By the Fourier transform and the same Gaussian bound,

$$
 \|g\|_2^2+\|g'\|_2^2\ll
 \int (1+t^2)\min(1,t^2)|\mathop{\mathrm{sinc}}\nolimits(t/2)|^{2N}dt
 \ll N^{-3/2}.
$$

This applies to the filtered sum by its bounded absolute coefficient sum. The sum of squared suprema over unit intervals is at most twice the sum of these two squared norms, by integrating the elementary fundamental theorem of calculus bound on each interval. The square measure $\sum_p d(\log p)/p\,\delta_{2\log p}$ has mass $O(d)$ per unit interval by Chebyshev's bound. For the kernel $e^{-|u-v|}$ the matrix of bin suprema has bounded row sum. Multiplying the bin bounds and using $2ab\le a^2+b^2$ proves $O(d^2 N^{-3/2})$ for the squared norm of the removed squares. Higher powers have exponentially small mass as in [the original argument](Tower.md).

For the other direction, fix any failing degree. On the dominant interval of §3, $|e^{z/2}-1|\ge e^{\Re z/2}-1$ is bounded below by a positive constant. Its contribution grows exponentially in norm by (2). The removed powers have the same small upper bound just proved independently of RH. Retain this one degree's positive weight. This proves (5). When the supremum $B$ of the rightward displacements in the tower is positive, this also gives the same logarithmic growth rate as the original test. I take the dominant threshold up to $H(B)$ and use the upper estimate of [Tower](Tower.md) with (2).

## 5. When a single ratio fails

For two exponential modes with equal sampling step let $m_k=a x^k+b y^k$ and define

$$
 D=m_0m_2-m_1^2,\quad S=m_0m_3-m_1m_2,\quad P=m_1m_3-m_2^2.
$$

Then $D=ab(x-y)^2,\ S=D(x+y),\ P=Dxy$. If $D\ne0$ the unordered nodes are the roots of $D X^2-S X+P$, and $D m_{k+2}=S m_{k+1}-P m_k$. This is the elementary two-mode Prony calculation. [TwoModes.lean](../TwoModes.lean) includes the singular cases, the amplitude reconstruction and the effect of a sign change. With additional modes the calculation is an approximation and a small determinant can amplify errors.

For distinct recovered nodes the amplitudes solve the first two equations, e.g. $a=(m_1-ym_0)/(x-y)$. A different input $m_k=ax^k+bkx^{k-1}$, with second term zero for k = 0, has $D=-b^2,\ S=2xD,\ P=x^2D$. A repeated node with a derivative thus behaves differently from two copies of the same geometric sequence.

There is another conditioning issue if the recovered amplitudes are $a=e^{-rZ}, b=e^{-Z}$, with $r=u+iv$ known and $Z=X+iY$ hidden. I get $X=-\log|b|$ and

$$
 F=\log|a|-u\log|b|=vY .
$$

For $v\ne0$, errors $\epsilon,\delta$ in the two logarithms cost at most $(\epsilon+|u|\delta)/|v|$ in Y. If $v(q_*)=0$, $v'(q_*)\ne0$ and Z is continuous there, the difference quotient gives $Y(q_*)=F'(q_*)/v'(q_*)$. This requires observations at nearby parameters. [CrossingPhase.lean](../CrossingPhase.lean) checks the conditional derivative formula and off-crossing error bound. It gives no transversality or error estimate for a particular measured crossing.

## 6. Doubling the scale

For the fixed pair in [Energy](Energy.md), write $D_N$ for the transform and $E_N=\|D_N\|_C^2$. I use either all powers or only primes consistently. Although $w_{2N}=w_N*w_N$, the reading $D_{2N}$ uses the original arithmetic atoms. Squaring $D_N$ instead puts mass on products of addresses. Let b be the supremum of the horizontal displacements. By the energy limits and the existence of noncentral zeros, the ratio $E_{2N}/E_N$ tends to $1/\sqrt2$ on joint RH and equals $H(b)^{2N+o(N)}$ off joint RH. Yet the earlier direction has exponentially small overlap with the later one,

$$
 \frac{|\langle D_{2N},D_N\rangle_C|}{\sqrt{E_{2N}E_N}}
 \le e^{(-7/8+o(1))N}.
$$

Use the unwindowed prefix

$$
 P(s)=e^{-s}\sum_{m\le e^s}\sqrt m\,c(m).
$$

By [Nested (7)](Nested.md), $e^{-bs}P(s)$ has bounded $L^2$ norm on every unit interval in $s\ge0$. For the prime-only version the deleted part of P is $O(1)$ by the square and higher-power estimate in Nested §5. For $N\ge3$ the windowed prefix is exactly

$$
 P_N(s)=e^{-s}\sum_{m\le e^s}\sqrt m\,c(m)w_N(\log m)
 =w_N(s)P(s)-\int_0^s e^{-(s-v)}w_N'(v)P(v)\,dv .
$$

This is partial summation and includes the decaying tail beyond the support. By the polarized prefix identity [Energy (4)](Energy.md),
$\langle D_{2N},D_N\rangle=2\int_0^\infty P_{2N}(s)\overline{P_N(s)}\,ds$.

For $-1<\theta<1$, both $e^{(b+\theta)s}w_N(s)$ and $e^{(b+\theta)s}|w_N'(s)|$ are bounded by $C H(b+\theta)^N$ with C uniform in that range. Indeed tilting and normalizing a uniform density produces a bounded probability density, uniformly for tilts in $[-1,3/2]$. Its N-fold convolution retains the same sup bound. For the derivative take the difference of two translates of $w_{N-1}$. There are $O(N)$ unit intervals on the support. The tilted causal kernel has $L^1$ norm $1/(1-\theta)$. Hence by the convolution inequality

$$
 \|e^{\theta s}P_N\|_{L^2(ds)}
 \ll \sqrt N\,(1+(1-\theta)^{-1})H(b+\theta)^N .
$$

Give the earlier prefix the positive tilt and the later one the negative tilt. Cauchy–Schwarz at $\theta=1-1/N$ bounds the absolute inner product by

$$
 O\left(N^2 H(b+1)^N H(b-1)^{2N}\right)
$$

since the logarithmic derivative of H on the compact real tilt range is bounded. The same argument works componentwise in the positive tower by using the common B and the summable squared constants from Nested §5 with weights $2^{-j}$.

For all real u,

$$
 u\le\log H(u)\le u+u^2/24
$$

by $ (2k+1)!\ge 6^k k!$ in the sinh series. Thus

$$
 \log H(b+1)+2\log H(b-1)-3\log H(b)
 \le -1+(3b^2-2b+3)/24\le-7/8.
$$

Dividing by the two norms gives the displayed bound. No spacing assumption occurs. The direction is chosen at N and reused at $2N$. This does not assert decay for every preassigned observable.

## 7. A real Gaussian scan

Use any fixed nonempty finite sum $R_{p,m}=\sum_{j\ge1}c_j\chi_j(\alpha_p^m)$ with nonnegative integer coefficients. These include the positive combinations in [SignClasses](SignClasses.md). I use the Laurent convention for the characters here. Use the level-one cusp form Δ. The completed product for $\prod_{j\ge1} L_j^{c_j}$ has only zeros, with no cancellation between factors. I use standard completed-function theory, the local bounds and the automorphy of these symmetric powers. [Newton–Thorne](https://arxiv.org/abs/1912.11261) · [Thorner, §§3 and 6](https://arxiv.org/pdf/2002.10450#page=16)

Let $b=\sup_\rho|\Re\rho-1/2|$ over zeros of the completion, counted with multiplicity. For positive integers N set

$$
 P_N(t)=\sum_{\log p\le2N}\frac{R_{p,1}\log p}{\sqrt{\pi Np}}
              e^{-(\log p)^2/(4N)}\cos(t\log p),\qquad
 A_N=\max_{1\le k\le N^2}P_N(k/N).
$$

Then

$$
 \lim_{N\to\infty}\frac{\log(1+\max(0,A_N))}{N}=b^2 .
$$

Moreover joint RH holds exactly when $A_N$ is bounded above along some unbounded sequence. The limit alone at zero is weaker than boundedness. The latter follows separately from positivity on the central line.

### Explicit formula

Write $\rho=1/2+x+i\gamma$. Use $e^{N(s-1/2-it)^2}$ against the logarithmic derivative of the completion on the lines 2 and $-1$. The horizontal segments can be chosen as in [Energy](Energy.md), now with Gaussian decay. The functional equation and conjugation combine the vertical sides into twice the real part of the right integral. Shifting the gamma terms alone to the center gives $G_N(t)=O(\log(N+2)/\sqrt N)$ for $0\le t\le N$ by Stirling. The gamma arguments have positive real part there. The Gaussian Fourier integral gives

$$
 S_N(t):=\sum_\rho e^{N(x^2-(\gamma-t)^2)}
           \cos(2Nx(\gamma-t))
 =G_N(t)-\sum_{p,m\ge1}
 \frac{R_{p,m}\log p}{\sqrt{\pi Np^m}}
 e^{-(m\log p)^2/(4N)}\cos(tm\log p).
$$

Terms $m\ge3$ cost $O(N^{-1/2})$ by absolute convergence. For squares Chebyshev's $\sum_{p\le x}\log p\ll x$ gives $O(1)$ by summing in unit log intervals. For the first powers above the cutoff use the same estimate and

$$
 u/2-u^2/(4N)=-(u-2N)/2-(u-2N)^2/(4N)
$$

to get $O(N^{-1/2})$. Thus $P_N(t)=-S_N(t)+O(1)$ uniformly. On joint RH all terms of S are nonnegative. In general $|S_N(t)|\ll(1+N^2)e^{Nb^2}$ by summability of $(1+\gamma^2)^{-1}$.

### Lower bound for the maximum

Suppose $b>0$. For any small positive $\varepsilon<b^2$, choose a zero with $x^2>b^2-\varepsilon/2$ and $\gamma\ge0$. Pick a nearby fixed $t_0>0$ so the maximum score $x^2-(\gamma-t_0)^2$ exceeds $b^2-\varepsilon$ and has a unique maximizing pair $(|x|,\gamma)$. Only finitely many ordinates can compete on a compact neighborhood. Two different score functions tie at most once, so such a choice exists. The strict positive gap to the other scores persists on a smaller neighborhood.

Write x for the positive displacement of this pair. Choose an integer k within $\pi/(2x)+1/2$ of $Nt_0$ so $\cos(2x(N\gamma-k))\le-7/8$. To do this first move the real argument to the nearest odd multiple of $\pi$, then round the resulting k. The phase error is at most $x\le1/2$. [Gaussian.lean](../Gaussian.lean) checks this step and the tail identity. For every sufficiently large N the chosen k is in the allowed range, and $k/N$ is in the neighborhood. Reflection and multiplicity reinforce the negative term. The rest is exponentially smaller by the gap, bounding one fixed Gaussian factor by a summable majorant for the infinite tail. The $O(1)$ error cannot hide this. This proves the lower rate for every sufficiently large N and hence the limit.

## 8. What a positive test can exclude

Here I separate three algebraic estimates from the arithmetic needed to apply them. In [Strip.lean](../Strip.lean) I take $|x|\le1/2$, write $u+iv=1-4(x+iy)^2/9$, and use

$$
 K(x,y)=\Re (u+iv)^{-4}
 =\frac{u^4-6u^2v^2+v^4}{(u^2+v^2)^4}.
$$

I have $u\ge8/9$ and

$$
 81(u^2-8v^2)=(9-4x^2-4y^2)^2+144y^2(1-4x^2)\ge0.
$$

Thus $K>0$. For $|y|\le1/10$, $u\le226/225$ and $|v/u|\le1/20$, giving
$K\ge(225/226)^4(1-6/400)/(1+1/400)^4>19/20$.
If the summable total over zeros with $x=\Re\rho-1/2,\ y=\Im\rho-t$ is strictly below $19/10$, there is at most one zero counting multiplicity in that closed ordinate window. Reflection in the critical line then forces any such zero onto the line. A height claim needs bounds at enough centers to cover the proposed interval.

For the compact probe $c=\cos(t/4),\ s=\sin(t/4)$, [Compact.lean](../Compact.lean) gives

$$
 2c^6-3c^5s+(30s^2c^4-6c^6)/16
 =c^4\bigl(30(s/4-c/5)^2+17c^2/40\bigr).
$$

Replacing $s$ by $-s$ proves the other sign. If $(A+iB)^2=400+(x+ig)^2$, then $A^2$ solves
$P(z)=z(z+g^2-400-x^2)-x^2g^2=0$.
For $|x|\le1/2,\ g\ge21$, $P(64/25)\ge1559/2500$ by taking $g=21,\ x^2=1/4$ for the minimum, and $P$ increases from there. Thus $|A|<8/5$. The height hypothesis enters explicitly here.

For the tilted probe in [Ellipse.lean](../Ellipse.lean), put $M>1/2,\ v=1/2-x>0$ and let $u>0$ be the real part of the square root of $M^2-1/4+(-v+ig)^2$ with positive real part. Eliminating the imaginary part gives

$$
 (u^2-v^2)(u^2+g^2)=(M^2-1/4)u^2.
$$

The difference of the two sides, as a quadratic in $u^2$, has one positive root, including when $g=0$. At $u=2Mv$ the difference equals
$v^2(4M^2-1)(g^2-4M^2x(1-x))$.
Hence $u\ge2Mv$ exactly when $g^2\le4M^2x(1-x)$.

Assume now $M\ge1,\ 0\le N\le M,\ 0<v\le1/2,\ u\ge2Mv$, and suppose the smaller open ellipse has been excluded, so $g^2\ge N^2(1-4v^2)$. In [Uniform.lean](../Uniform.lean) the identity gives

$$
 \begin{aligned}
 u^2(M^2-u^2-N^2(1-4v^2))
 &= (u^2-v^2)(g^2-N^2(1-4v^2))\\
 &\quad +(u^2/4-N^2v^2)(1-4v^2)\ge0 .
 \end{aligned}
$$

Since $M^2-u^2\le 2M(M-u)$ and $N^2v^2\le M^2v$, I obtain
$1/2-(u/(2M)-v)\ge N^2/(4M^2)$.
The smaller ellipse exclusion remains an input. I make no numerical exclusion claim from these estimates.
