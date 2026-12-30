# The price of replacing fractional weights by whole prime letters

[Original metric and chord construction](MatchingBudget.md) · [Joint price](JointPrice.md)

## The exact tradeoff in exponential rates

Let $I_N=[N/2,3N/2]$ and $a=1/2$. Use the same N-fold spline and target test as in [MatchingBudget](MatchingBudget.md),
$$
 f(y)=y w_N(y)e^{-(1/2+it_N)y}.
$$
Work on any sequence of depths with $c_*/N\le|t_N|\le C_*$ for fixed positive constants. The desired complex values $d_N$ satisfy $0<c_0\le |d_N|\le C_0$. The nonvanishing central hits of the [uniform](MatchingBudget.md) and [mixed](MixedScan.md) schedules on cubic RH are examples. The optimization below does not require RH for prescribed targets satisfying these inequalities.

A word is a subset of distinct, eligible primes in the window, carrying the actual integer signs $C=1,\ S=-2$. It has J active letters. Its response must differ from $d_N$ by at most $N^{-3}$. Its W price is the centered area of its count, including the original two endpoints. Given a nonnegative rate $\lambda$, allow $\limsup N^{-1}\log W\le\lambda$. Define
$$
 H(t)=e^t\frac{\sinh(at)}{at},\quad H(0)=1,\quad
 \Lambda(t)=\log H(t),\quad I(s)=\sup_t(st-\Lambda(t)).
$$
I ask how small the exponential rate of J can be. I impose the tolerance at every sufficiently large depth of the sequence. The answer is
$$
 \boxed{\displaystyle
 j(\lambda)=\min_{I(s)\le\lambda}\left(\frac{s}{2}+I(s)\right)
 =\sup_{0<\theta\le1}
 \frac{-\Lambda(-\theta/2)-(1-\theta)\lambda}{\theta}.}       \tag{1}
$$
Every admissible family has $\liminf N^{-1}\log J\ge j(\lambda)$. I realize the limit with a balanced family at all sufficiently late depths, using whole C and S labels with no repeats inside one window. This is an existential construction. It queries the target and uses free choice of a subset. It cannot reconstruct all other readings.

Let $s_*=\Lambda'(-1/2)$ and $\lambda_*=I(s_*)$. The minimizing s is 1 for rate zero. For $0<\lambda<\lambda_*$, take $s\in(s_*,1)$ with $I(s)=\lambda$. For larger budgets take $s=s_*$. In particular,
$$
 j(0)=1/2,\quad s_*\simeq0.9585059175,\quad
 \lambda_*\simeq0.0103519903,\quad
 j(\lambda_*)=j(\infty)=-\log H(-1/2)\simeq0.4896049490.
$$
At the central scale $X=e^N$ a matching-efficient word can need $X^{1/2+o(1)}$ prime letters. Allowing an arbitrarily high matching bill only lowers that exponent by about 0.010395. The four-site construction uses free multipliers and therefore pays a different price.

## A direct bound for every word

Write V for its cumulative signs and take a minimizing constant d between its smallest and largest values, so $|V-d|\le2J$. For $\theta\in[0,1]$ set $t=-\theta/2$. The probability density of one increment tilted by $e^{ty}/H(t)$ has N-fold density
$$
 w_{N,t}(y)=e^{ty-N\Lambda(t)}w_N(y).
$$
The density and its derivative have uniformly bounded sup norms for $N\ge3$. Indeed convolve three bounded interval densities with bounded variation first. Further convolution with probability measures does not increase those bounds. The constants can be uniform for t in the compact range in question. Thus
$$
 |f'(y)|\ll N(1+|t_N|)e^{N\Lambda(t)}e^{-(1-\theta)y/2}.
$$
The endpoint values vanish. Integrate by parts with $V-d$ and apply Hölder to
$(|V-d|e^{-y/2})^{1-\theta}|V-d|^\theta$. This gives the finite price inequality
$$
 \left|\sum_{p\in J}\sigma_p f(\log p)\right|
 \ll N(1+|t_N|)H(-\theta/2)^N\,W^{1-\theta}(2NJ)^\theta.         \tag{2}
$$
The endpoints use the corresponding single factor. Taking logs for $\theta>0$ proves the dual lower bound in (1). In particular $\theta=1$ needs no W control at all.

For the equality of the two scalar optimizations, strict convexity of $\Lambda$ follows because its second derivative is the variance of a nonconstant tilted increment. Its derivative maps the real line onto $(1/2,3/2)$, as follows from differentiating the displayed H. Thus the rate function $I$ is differentiable on that interval and infinite at and beyond its endpoints, by the large-argument asymptotics of H. Its derivative at zero is 1. Thus I decreases to zero on the left of 1 and $s/2+I(s)$ has its minimum at $s_*$. At the interior budget choice take $\theta=-2I'(s)$. Then $I(s)=-\theta s/2-\Lambda(-\theta/2)$, giving equality. At the unconstrained choice use $\theta=1$, and at zero budget take $\theta\downarrow0$. The general lower bound for every feasible s follows by inserting the same tilt in the supremum defining I.

## Realization on actual primes

Fix the minimizing $s$ and take $t=I'(s)$. Near $y=Ns+O(1)$ put $A(y)=y e^{-y/2}w_N(y)$. Then
$$
 A(y)\asymp \sqrt N\, e^{-N(s/2+I(s))},\qquad
 |A'(y)|\ll A(y).                                                \tag{3}
$$
Here is a justification of the local limit used in (3). For the tilted increment, subtract its mean s and let its characteristic function be $\psi$. Its expansion is $1-\sigma^2 u^2/2+O(|u|^3)$, with $\sigma^2>0$. Its modulus is strictly below 1 away from zero and tends to zero like $O(1/|u|)$ by the interval density. Fourier inversion with $u=v/\sqrt N$ gives a Gaussian integral for $\sqrt N\,w_{N,t}(Ns+O(1))$, uniformly for bounded shifts. Near zero the integrand is bounded by $e^{-c v^2}$, and away from zero reserve four powers of $\psi$ for integration and use a geometric bound for the rest. One extra v gives $w_{N,t}'=O(1/N)$. Undoing the tilt proves (3).

Choose $h=\min(1,\pi/(4|t_N|))$. The two response vectors $f(Ns)$ and $f(Ns+h)$ have angle with sine at least $c/N$ in absolute value, so they span the real plane. Solve for signed real coefficients giving $d_N$. Each coefficient is $O(N/A(Ns))$ by (3). Approximate each coefficient by an even integer within one unit. Use C primes for positive coefficients and S primes for negative ones, each once and with its original value. Choose their log locations within $N^{-8}$ of the corresponding site. The sum of the magnitude errors from integer rounding is $O(A(Ns))$. Moving the sites costs $O(N^{-7})$ by (3). All constants can depend on the fixed bounds on $d_N,t_N$.

Such prime lists exist. For a fixed C or S class, apply [Thorner and Zaman, Corollary 1.3](https://arxiv.org/pdf/1803.02823#page=3) with a sufficiently large power saving in log x. Subtract the two endpoints of each short log interval. This gives $\gg e^{sN}N^{-9}$ eligible primes, whereas $j(\lambda)\le1/2<s_*\le s$. The fixed exceptional zero contributes a smaller order. The two neighborhoods are disjoint.

If the two groups have nonzero combined balance, cancel it using a final group at $\log p=5N/4+O(N^{-8})$. The balance is even so an integral correction is possible with one class. Since $\|w_N\|_\infty$ is bounded and $j\le1/2$, the added response is $O(\mathrm{poly}(N)e^{-N/8})$. The number of letters changes by at most a constant factor. There are now as many C as twice the number of S, and the error is eventually below $N^{-3}$. With the zero centering choice, the cost is at most the sum of the individual absolute impulse costs, so
$$
 W\ll J e^{-sN/2}\le \exp\big(N I(s)+O(\log N)\big).
$$
This proves attainability at the stated exponential rates. For the true cubic targets on nonvanishing hits under RH, the closer chord construction in [MatchingBudget](MatchingBudget.md) even gives $W\asymp N^{-1/2}$ at bounded t, with $J=e^{N/2+o(N)}$. To see the count upper bound in that version, each retained triple has individual price at least $e^{-N/2-O(\sqrt N)}N^{-3}$, and the additive cost of all retained triples is bounded. The lower bound on their count follows from (2).

The letter bound applies to nonvanishing target subsequences. A window whose target is already smaller than the tolerance can use the empty selection. The estimates do not assign arithmetic height to a real coefficient or treat a label as free arithmetic information. This proof is written mathematics.
