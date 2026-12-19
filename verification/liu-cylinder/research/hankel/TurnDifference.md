# What survives a full turn?

*Research note · Nick Scott · 19 December 2026*

Take three consecutive readings of the cumulative split-prime weight at $n,8n,64n$. Join the points in that order and close the triangle. Its signed area measures a difference between two adjacent stretches of the prime cylinder. Reversing the walk isolates the difference in one quaternion coordinate.

The point of using $8$ is geometric. In the [two counting ellipses](FullTurn.md) three doublings restore the three signed colors, even when the counts have risen. Here I keep the same spacing and plot **accumulated prime weight** on the vertical axis. The two heights have different definitions.

For the splitting field $W$ of $X^3-X-1$, the area gives the exponential rate of Liu’s optimal constant. We can even let the polynomial degree used to fit the data change from point to point. The finite geometry and the averaging inequality below have Lean proofs. The application to the zeros is a written argument. The final arithmetic bound remains open.

## 1. Two consecutive stretches

Write $\mathcal P$ for the primes at which the cubic has three distinct roots. Thus $23$ is excluded. Put

$$
\vartheta(x)=\sum_{\substack{p\le x\\p\in\mathcal P}}\log p,\qquad
P(x)=\prod_{\substack{x<p\le8x\\p\in\mathcal P}}p .
$$

An empty product is one. The first comparison is

$$
\begin{aligned}
G_1(x)
  &=\log P(x)-\tfrac18\log P(8x)\\
  &=\vartheta(8x)-\vartheta(x)
       -\tfrac18\{\vartheta(64x)-\vartheta(8x)\}.
\end{aligned}
$$

The second interval is eight times as long as the first. The expected linear term $x/6$ disappears exactly. In fact the same holds for every affine function.

For the three points $(t,\vartheta(t))$ with $t=x,8x,64x$, the middle point lies $8G_1(x)/9$ above the chord, with its sign. The oriented area is $-28xG_1(x)$ by the determinant formula.

**What the paint reads.** Put the horizontal and vertical increments of an edge along $j,k$. Multiply $1+w v$ in traversal order, with $w$ central and $w^3=0$, using the [original path product](PaintPath.lean). The linear term vanishes on closing. If $E$ is the sum of squared edge lengths including the chord, the result is

$$
1+w^2\left(\frac E2-56xG_1(x)i\right).
$$

Walking backward preserves $E$ and reverses the sign of the $i$ component. Forward minus backward is exactly $-112xG_1(x)w^2i$. The Lean representation stores twice the quadratic coefficient in its mixed slot. [TurnPaint](TurnPaint.lean) gives both the chord calculation and the identity in the original algebra.

**One concrete pair.** The first stretch from $59$ to $472$ contains 11 split primes. The next, ending at $3776$, contains 72. Their logarithms give $G_1(59)\approx-7.0603980$. Move up a full turn and $G_1(472)\approx4.5895893$. Just counting on the first pair would give $11-72/8=+2$, the opposite sign.

## 2. More turns, with the trend free to vary

Let $Sf(x)=f(8x)$. Define

$$
T_0=S-1,\qquad T_{d+1}=(1-8^{-(d+1)}S)T_d,
\qquad G_d=T_d\vartheta.
$$

The polynomial of this operator is

$$
g_d(z)=(z-1)\prod_{j=1}^d(1-z/8^j)
      =\sum_{k=0}^{d+1}c_{dk}z^k .
$$

For any fixed string of $d+2$ samples, adding a polynomial of degree at most $d$ in the **level** leaves the reading unchanged. The polynomial may be chosen anew for each string. A geometric sequence of ratio $z$ is multiplied by $g_d(z)$. For $1<|z|<8$ and every $d\ge1$,

$$
|g_d(z)|\ \ge\ \tfrac67 |g_1(z)|\ >0.
$$

Indeed the remaining factors are bounded below in product by $1-\sum_{j=2}^{\infty}8^{1-j}=6/7$. This compares a single mode with its first reading. It does not control interference between modes. [TurnDifference](TurnDifference.lean) proves the finite identities and the uniform lower bound.

For $r>0$ write

$$
L_d(r)=\sum_k |c_{dk}|r^k=(1+r)\prod_{j=1}^d(1+r/8^j).
$$

The equality follows from alternating signs. Hence $1\le L_d(r)\le(1+r)e^{r/7}$ uniformly in $d$ for each fixed $r$. At $r=8$ the sharper bound $L_d(8)\le21$ follows by induction from $L_{k+1}(8)\le3(7-8^{-k})$. Thus errors at the sample points bounded by $A8^k$ cost at most $21A$ in the difference. See [TurnEnvelope](TurnEnvelope.lean).

**The best fit.** For any data $f$ on a string starting at $x>0$,

$$
\boxed{
\min_{\deg q\le d}\ \max_{0\le k\le d+1}
  \frac{|f(8^kx)-q(8^kx)|}{r^k}
  =\frac{|T_df(x)|}{L_d(r)} .
}
$$

The lower bound follows by applying the operator to the residuals. For equality set $b=T_df(x)/L_d(r)$. Add $b(-r)^k$ to the observed values. The new reading vanishes since $g_d(-r)=-L_d(r)$. Interpolate through the first $d+1$ adjusted samples. Their polynomial must also hit the last adjusted sample because the final coefficient $c_{d,d+1}$ is nonzero. This gives a real fit for real data. [TurnMinimax](TurnMinimax.lean) proves the lower bound and constructs the alternating residual over $\mathbb C$ at positive integer starts.

Taking $r=\sqrt8$ and dividing by $\sqrt x$ now measures each residual in units of the square root of its own level. At $x=59$ the best straight line gives approximately $1.3624903$ before dividing by $\sqrt{59}$.

## 3. What one short stretch measures

Keep the admissible parameters in [Liu’s Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42) fixed. For $W$ let $\alpha=\sup_\rho(\Re\rho-1/2)$ over nontrivial zeros of $\zeta_W$. By [Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=45),

$$
\alpha=\lim_{T\to\infty} T^{-1}\log(1+C_W(T)).
$$

Put $U_d(t)=e^{-t/2}G_d(e^t)$. Use either sign $s\in\{1,-1\}$ and write $y_+=\max(y,0)$. For an integer $M\ge3$ set $I_M=[M,M(\log M)^4]\cap\mathbb N$.

**One degree per stretch.** Choose any integer $d=d(M)\ge1$, with no upper bound, and either sign, also allowed to change with $M$. For each of

$$
Y_M=\max_{n\in I_M}\frac{(sG_d(n))_+}{\sqrt n}
\quad\text{or}\quad
Y_M=\sum_{n\in I_M}\frac{(sG_d(n))_+}{n^{3/2}},
$$

we have $\log(1+Y_M)/\log M\to\alpha$.

**Proof.** I use the kernel argument in [Short windows, Sections 1–3](../prime-lists/ShortWindows.md). To make clear which estimates must be uniform, write

$$
H(t)=e^{-t/2}\{\vartheta(e^t)-e^t/6\},\qquad
D(t)=e^{-3t/2}\sum_{p\in\mathcal P}(e^t-p)_+\log p-e^{t/2}/12 .
$$

Away from jumps, $H=(\partial_t+3/2)D$. The integrated explicit formula and its forward difference there give
$|H(t)|\ll(1+|t|)^2e^{\alpha t_+}$.
For each distinct zero $\rho$ with $\Re\rho>1/2$ put $z_*=\rho-1/2$. The normalized positive density $g$ and the divided kernel $h_*$ satisfy

$$
\begin{gathered}
|h_*|\le C_*g,\qquad g(v)\ll\exp(-c e^{|v|/2}),\\
(g*H)(t)=O(1),\qquad
(h_* * H)(t)=b_*e^{z_*t}+O(1),\\
b_*=-m_\rho\widehat h_*(z_*)/(6\rho)\ne0.
\end{gathered}
$$

Here $m_\rho$ is the field multiplicity and the transform uses $e^{-zv}$. To obtain the last line, move the derivative onto the kernels by integration by parts. In the absolutely convergent expansion of $D$ the coefficient $-m_\rho/(6\rho(\rho+1))$ then acquires the factor $z_*+3/2=\rho+1$. The bounded remainder stays bounded under convolution with either kernel and its derivative. This avoids differentiating the infinite series term by term.

Put $L=\log8$. Since $g_d(8)=0$ for $d\ge1$,

$$
U_d(t)=\sum_k c_{dk}8^{k/2}H(t+kL).
$$

The envelope in Section 2, used also at $r=8^2$ to absorb powers of $k$, gives, **uniformly in the degree**,

$$
\begin{aligned}
|U_d(t)|&\ll(1+|t|)^2e^{\alpha t_+},\\
(g*U_d)(T)&=O(1),\\
(h_* * U_d)(T)&=b_*g_d(8^\rho)e^{z_*T}+O_*(1).
\end{aligned}
$$

The factor $8^\rho=\exp(\rho L)$ has modulus strictly between one and eight. The six-sevenths bound therefore applies. Positivity, domination and $2(sy)_+=|y|+sy$ give

$$
(g*(sU_d)_+)(T)\ge c_*e^{\Re z_* T}-O_*(1)
$$

with a positive constant independent of $d,s,T$. Truncating to $|t-T|\le2\log T+O(1)$ costs $O((1+T)^2e^{(\alpha-c')T})$ for some $c'>0$, by the double exponential tail. If $\alpha>0$ choose $\Re z_*$ arbitrarily close to $\alpha$ and above $\alpha-c'$. No zero attaining the supremum is needed.

**Passing to integer starts.** On $n\le x<n+1$ the change of $\vartheta(8^kx)$ from its left endpoint is at most $8^k\log(8^k(n+1))$. The same envelope gives

$$
\sup_{d\ge1}|G_d(x)-G_d(n)|\ll\log(n+1).
$$

Take $T=\log M+2\log\log M$. The log interval has half-width $2\log\log M=2\log T+o(1)$. Shrink it by one at each end for the lower bound. Every cell it meets then starts in $I_M$. Bound $g$ by its supremum, substitute $x=e^t$, and integrate $x^{-3/2}dx$ over each cell. The total variation error is $O(M^{-1/2}\log M)$. This proves the lower rate for the sum and hence for the maximum, since $\sum_{I_M}1/n=O(1+\log\log M)$. The uniform pointwise bound proves both upper rates and covers $\alpha=0$.

## 4. One start that works for every degree

Now let the degree depend on the individual integer $n$, even after inspecting the data. Take $\delta>0$ fixed. The stretch is wider in this statement. For either sign define

$$
V_s(n)=\inf_{d\ge1}\frac{(sG_d(n))_+}{\sqrt n},\qquad
J_M=[M,M^{1+\delta}]\cap\mathbb N .
$$

Then

$$
\boxed{\displaystyle
\lim_{M\to\infty}\frac{\log(1+\max_{n\in J_M}V_s(n))}
                         {(1+\delta)\log M}
=\alpha .}
$$

The same limit holds with $\sum_{n\in J_M}V_s(n)/n$ in place of the maximum. The order of the maximum and infimum matters. If $\alpha>0$ then, in every sufficiently late stretch, there is a single start at which **every** positive degree gives a large positive difference. There is another start where every degree gives a large negative difference. The degree can be unbounded. The sign in this statement is common to the stretch.

### The cost of changing degree

Use the weight $w(v)=(e^{-2|\cdot|/3}*g)(v)$. It is comparable above and below to $e^{-2|v|/3}$ by positivity and the kernel tails, so it dominates $g$ up to a fixed factor. It also satisfies $w(v)\le4w(v-L)$. This is the reason for the exponent $2/3$.

For fixed $T$ put $a_j(t)=s\,w(T-t)U_{j+1}(t)$ with $j\ge0$. The exact recursion gives

$$
U_{j+2}(t)=U_{j+1}(t)-\frac{\sqrt8}{8^{j+2}}U_{j+1}(t+L).
$$

Consequently $|a_{j+1}(t)-a_j(t)|\le(7/32)8^{-j}|a_j(t+L)|$. Put $B(t)=\sup_j|a_j(t)|$ and $F(t)=\inf_j(a_j(t))_+$. These are measurable as countable extrema. Both are integrable by the uniform growth estimate and $\alpha\le1/2<2/3$.

Summing the geometric series bounds $|a_j(t)-a_0(t)|$ by $B(t+L)/4$. Thus

$$
B(t)\le |a_0(t)|+B(t+L)/4,\qquad
|a_0(t)|+a_0(t)\le2F(t)+B(t+L)/2.
$$

Integrate over the line, use translation invariance and eliminate $\int B$. This gives the following estimate for either sign,

$$
\boxed{6\int F\ \ge\ \int |a_0|+3\int a_0 .}
$$

[TurnAdaptive](TurnAdaptive.lean) proves the weighted step bound and this integral inequality with the stated integrability and order assumptions.

### Getting back to the primes

The signed mean $\int a_0$ is bounded. Indeed $g*U_1=O(1)$ and the additional exponential is integrable. Fubini applies by the same growth and tail estimates. Since $w$ dominates $g$, the divided-kernel calculation in Section 3 gives $\int|a_0|\ge c_*e^{\Re z_* T}-O_*(1)$. This time only the first degree enters that calculation.

Take any fixed $0<\varepsilon<\delta/2$ and set $T=(1+\delta-\varepsilon)\log M$. Truncate at $|t-T|\le(\varepsilon/2)\log M$. The discarded integral is at most

$$
O_\delta\!\left((1+\log M)^2 e^{\alpha T}
 M^{-(2/3-\alpha)\varepsilon/2}\right).
$$

If $\alpha>0$ choose $\Re z_*$ close enough to $\alpha$ to dominate this error. The retained interval lies strictly inside the log interval for $J_M$. The cell bound of Section 3 passes to the infimum since the error is uniform over all degrees and positive part is 1-Lipschitz. Integrating over the cells gives the lower rate $(1+\delta-\varepsilon)\Re z_*$ on the $\log M$ scale for the sum, hence also for the maximum since $\sum_{n\in J_M}1/n=O_\delta(\log M)$. Let $\Re z_*$ approach $\alpha$ and then let $\varepsilon$ decrease to zero. The uniform bound in Section 3 gives the upper rate, including when $\alpha=0$.

## 5. A question about integers

Let $\ell(n)$ be the number of binary digits of $n$ and $K_n=\lfloor\sqrt n\rfloor\,\ell(n)^3$. The following is one entirely arithmetic question.

**Do arbitrarily large integers $M$ exist such that every integer $M\le n\le M\ell(M)^4$ satisfies**

$$
P(n)^8\le 2^{K_n}P(8n)\quad ?
$$

The same question can use the opposite direction, $P(8n)\le2^{K_n}P(n)^8$. Either one alone suffices. The direction can even be chosen separately for each whole stretch.

Indeed the log difference is $8G_1(n)$. If $\alpha=0$, Section 3 bounds both signs by $O(\sqrt n\log^2 n)$ before normalization, so both inequalities eventually hold. If $\alpha>0$, Section 3 forces both kinds of violation in each sufficiently late stretch, since $\ell(M)\ge\log M$. A positive answer is therefore equivalent to $\alpha=0$. In this $S_3$ example the two nontrivial Artin factors are entire, as in the [factorization used for the positive average](../prime-lists/PositiveAverage.md). By [Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42) the question is equivalent to $C_W(T)=o(T)$. The holomorphy input matters for this step.

**Even a choice of degree will do.** For a version on $M\le n\le M^2$ put

$$
R_0(n)=P(n),\qquad R_{d+1}(n)=R_d(n)^{8^{d+1}}/R_d(8n),
\qquad b_d=8^{d(d+1)/2}.
$$

These are positive rationals with $\log R_d(n)=b_dG_d(n)$. By Section 4 it suffices, on arbitrarily late such stretches, to pick a single sign $s$ and for **each** $n$ find **some** positive degree with $R_d(n)^{8s}\le2^{b_d K_n}$. One can clear the denominators. Conversely $\alpha=0$ eventually permits every degree and both signs. This is a logical relaxation of the required choice. Computing high-degree products may be expensive.

### What is still missing

I do not have an independent proof of the product inequality on arbitrarily late stretches. The calculation identifies the exponential rate and uses Liu’s criterion at the last step. It gives no same-cutoff estimate for his optimized constant. For a comparison at that scale see the [corrected list calculation](../prime-lists/Direct.md).

The [finite replay](../prime-lists/turn_difference.py) checks the two definitions of a split prime through $1{,}933{,}312$, the four adjacent product comparisons starting at $59\cdot8^j$ for $0\le j\le3$, straight-line fits for $1\le n\le30{,}208$ and rational polynomial fits through order 16. Its finite checks do not enter the limiting argument.
