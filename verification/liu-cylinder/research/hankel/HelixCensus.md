# Counting the entire prime helix

A measurement can agree with another one for a long time. When should two starts count as the same pattern? I count them once exactly when **both ellipse counts agree at every point of the infinite grid**. There are finitely many such patterns at any positive height. Their number depends on the number of balanced prime directions, independently of the chosen primes.

On the axes 2, 3 and 29 at height 108, there are [140 patterns](HelixColors.md). In 40 of them, the two counts agree forever. The other 100 eventually show a difference. The [three-color drawing](HelixColorPi.md) separates them by their residual sign. The [signed count](HelixSign.md) recovers the turn modulo three.

## What is counted

Let $A(n)$ and $B(n)$ count the integer solutions at level $n$ of

$$
x^2+xy+6y^2=n,\qquad 2x^2+xy+3y^2=n.
$$

Write $M=A+2B$ and $D=A-B$. Choose a list $p_1,\ldots,p_d$ of [independent balanced primes](EllipseTower.lean). The grid of a positive integer $n$ is the function that sends each $k\in\mathbb N^d$ to the pair of counts at $n\prod_i p_i^{k_i}$. Fix $M(n)=2N>0$. The three populations are

* $T_d(N)$ for all distinct grids.
* $Q_d(N)$ for those with $D=0$ at every point.
* $V_d(N)$ for those where some point has $D\ne0$.

Thus $T_d=Q_d+V_d$. Many integer starts can give the same function and contribute just one grid.

Strip off the listed prime powers and put $x_i=1+v_{p_i}(n)$. Write $w=\prod_i x_i$. For each positive $x$ with $w\mid N$, the residual half-height is $u=N/w$. Put $\chi(c)=0,1,-1$ according as $c\equiv0,1,2\pmod3$. The [parameter set](HelixMarks.lean) uses one entry for each distinct pair

$$
(x,r),\qquad r=2b\chi(c),\qquad bc=u.
$$

At $k$ the height and difference are

$$
M_k=2u\prod_i(x_i+k_i),\qquad D_k=r\prod_i\chi(x_i+k_i).
$$

The [inverse proof](HelixCensus.lean) uses heights to recover $x$ and one chosen offset to recover $r$. Every admissible pair occurs, including the zero colors. This is the step that makes an enumeration of parameters a count of the original grids.

## One extra direction

Prepending a slot of size $a$ uses up that factor of $N$. The other slots and the residual color form a pattern at $N/a$. Distinct sizes give disjoint sets. This yields the [divisor rule](HelixDivisors.lean)

$$
T_{d+1}(N)=\sum_{a\mid N}T_d(N/a).
$$

The same rule holds for each part of the population. The subtlety is the first row, where there are no prime directions. All $c$ divisible by 3 give the same residual color, zero. Every other divisor gives a different nonzero absolute value $2N/c$. The [base proof](HelixBase.lean) uses $c=3$ as the single representative of the zero class when it exists. In particular

$$
Q_0(N)=[3\mid N],\qquad V_0(N)=\sum_{c\mid N}[3\nmid c].
$$

Writing $\tau_j(m)$ for the number of ordered factorizations of $m$ into $j$ positive factors and setting it to zero off the positive integers, this gives

$$
Q_d(N)=\tau_{d+1}(N/3),\qquad
V_d(N)=\tau_{d+2}(N)-\tau_{d+2}(N/3).
$$

The last display is a direct interpretation of the recurrences. The Lean proofs proceed via convolution.

## Where the extra zeta factor enters

For $\Re s>1$ the following Dirichlet series converge absolutely. Write $q=3^{-s}$ and $Z=\zeta(s)$.

| Coefficient | Sum of the coefficients times $N^{-s}$ | Lean |
| --- | --- | --- |
| $Q_d(N)$ | $qZ^{d+1}$ | [silent_series](HelixSilentSeries.lean) |
| $V_d(N)$ | $(1-q)Z^{d+2}$ | [active_series](HelixActive.lean) |
| $T_d(N)$ | $((1-q)Z+q)Z^{d+1}$ | [grid_series](HelixSeries.lean) |

One added prime direction multiplies each series by one ordinary Riemann zeta factor. This statement concerns the count of grids as the height varies. It calls for no iteration of a field construction.

Use the formulas in the middle column to continue the functions away from $s=1$. At $\Re s>0$, $q$ is nonzero and $|q|<1$. Thus the first two formulas vanish at precisely the zeta zeros in that region. If a zero of $Z$ has order $m$, the [three orders of vanishing](HelixOrders.lean) there are

$$
(d+1)m,\qquad (d+2)m,\qquad (d+1)m.
$$

For the third formula the remaining factor equals $q$ at the zero. Elsewhere that factor may contribute additional zeros. At a common zero the identity $V(s)=(3^s-1)ZQ(s)$ still makes sense without taking a quotient. These conclusions use the continued formulas. The proof of absolute convergence of the original sums applies on $\Re s>1$.

The variable $N$ is half the initial height. Counting these patterns does not weigh their frequency among prime starts. That distinction matters for the [open arithmetic estimate](TurnStack.md).

## How far to visit

Put $P=\prod_i p_i$. At height $4\cdot3^k$ take the paired readings at $P$ and $P/p_i$ for every $i$. If the corresponding heights are $Y$ and $Y_i$, then

$$
x_i=\frac{Y_i}{Y-Y_i}.
$$

A zero in the product of color factors at $P$ requires $x_i\equiv2\bmod3$. Since $\prod_i x_i\mid2\cdot3^k$, there can be at most one such coordinate. It must equal two. Omitting that prime restores a nonzero factor at every coordinate. [The fixed schedule](HelixFixed.lean) therefore determines the full grid in $d+1$ visits. The [height and visibility proof](HelixOmit.lean) gives the two recovery steps.

For $k\ge d$ this number is optimal among fixed schedules whose multipliers are at most $P$. The [witnesses](HelixMasks.lean) have all $x_i=3$, or all but one equal to 3 with the remaining slot equal to 2. In the former case a distinguishing visit has to use every prime, hence equals $P$. In the latter it must use every other prime and omit the exceptional one. Using all the primes would force the visit to be $P$ and mask the exceptional coordinate. The [lower bound](HelixOptimal.lean) realizes two different colors for each witness row. The resulting $d+1$ requirements are disjoint.

A fixed schedule is selected before seeing the answers. This lower bound leaves room for the adaptive [height-108 method](HelixColors.md).

## Reproduction

The proof groups are [helix-population](../../../lean437/scopes/helix-population.json) and [helix-optimal](../../../lean437/scopes/helix-optimal.json). The [finite regression](../prime-lists/helix_census.py) checks 360 populations against the ordered-factorization formulas and 30 tests of the fixed schedule. See the [theorem statements and proof dependencies](../../independence/README.md).
