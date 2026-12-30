# A list of 201 sites and the first positive score

The quantifier in [TurnLimits](TurnLimits.lean) ranges over all finite lists. An adversarial review asked whether an upper bound for short lists can replace that quantifier. [TurnListBoundary](TurnListBoundary.lean) gives a counterexample for abstract kernels and two sufficient conditions for a bound independent of list length. The last condition uses the sign of a sum of squares.

## A sharp threshold in one example

Use one label and a constant $c>0$. Define

$$
F(0)=-2c,\qquad
F(x)=\frac{499c}{50000}\cos(2\pi x/40)\quad(x\ne0).
$$

For starts $s_i$, nonnegative heights $b_i$ and $E=\sum_i b_i^2$, the score is

$$
 Q=\frac12\sum_{i,j} b_i b_j F(s_j-s_i).
$$

The diagonal contributes $-cE$. The inequality $2b_i b_j\le b_i^2+b_j^2$ gives
$Q\le((n-1)u/2-c)E$ whenever $F\le u$. On the lattice $s_i=40i$ with unit heights every off-diagonal entry equals $499c/50000$, so the estimate with this value of $u$ is exact.

* At 201 sites the greatest possible value of $Q/(cE)$ is $-0.002$.
* At 202 sites the lattice gives $0.00299$.
* At horizon $T=40n$ its ratio $Q/(TE)$ tends to $499c/4000000>0$.

The lattice obeys strict same-label separation for any $0<\beta\le1/10$. Its samples see the peaks of an oscillation whose average over a period is zero.

The Lean theorem `threshold` allows room for perturbing all entries. It assumes an upper bound $0.009991c$ throughout, the given diagonal and a lower bound $0.00997c$ on all nonzero lattice differences of one label. It proves $Q\le-0.0009cE$ for up to 201 sites, exhibits a positive 202-site list and refutes `Sublinear`. The theorem `wave_example` verifies those hypotheses for the displayed kernel. This is a synthetic example. A kernel built from the prime powers of a number field has additional restrictions.

For a kernel of the form `TurnPulse.field`, `signed_obstruction` also requires exchange symmetry, the stated density limit, the diagonal and the lattice lower bound. It applies [the existing transfer](TurnLink.lean) by contraposition. Its assumptions include the lattice lower bound for arbitrarily large differences.

## The sign that controls all lists

Suppose real functions $v_k(g,t)$ satisfy, for each fixed pair of labelled starts,

$$
 F(g,h,u-t)=R(g,h,u-t)-\lim_{n\to\infty}\sum_{k<n}v_k(g,t)v_k(h,u).
$$

On a finite list, each subtracted term reduces the score by
$\tfrac12(\sum_i b_i v_k(g_i,s_i))^2$. A cosine of a difference supplies a cosine coordinate and a sine coordinate. Changing the sign in front of these squares reverses their effect on every list. `gram_sum`, `phase` and `limit_squares` check these steps. Each limit is taken with the list fixed.

* In `diagonal_cap` assume $D\ge0$, $R(g,g,0)\le2D$, and $R(g,h,x)\le0$ whenever $g\ne h$ or $|x|>\beta$. Then $Q\le DE$ for every horizon. Different labels may share a start. This is why the hypothesis for $g\ne h$ includes $x=0$.
* In `diagonal_error` an additional allowance $\varepsilon\ge0$ at every ordered pair raises the bound for the remainder to $(D+n\varepsilon/2)E$. Zero padding can be removed first.
* In `geometric_cap` take finitely many labels and allow $R(g,h,x)\le C q^{\lfloor |x|/\beta\rfloor}$ for $C\ge0$ and $0\le q<1$. Each distance band contains at most two active sites per label, one on either side of the reference site. The result is $Q\le C|\mathcal G|E/(1-q)$.

These implications hold for the actual `pairSum`, `fits` and `Cap` in [TurnLists](TurnLists.lean). To use one for a given arithmetic kernel one must supply its decomposition and the corresponding inequalities for $R$. The [dependency review](../../independence/README.md) lists the checked declarations and their precise hypotheses.
