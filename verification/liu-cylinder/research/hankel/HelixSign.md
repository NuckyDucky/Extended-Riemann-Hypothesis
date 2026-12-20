# Reading the three-step turn from signed counts

On three axes at height 20, we see **17 circles and 8 diamonds**. Their difference is 9. Drop one axis, triple the height to 60, and count only the squares. There are **9**. This equality is an example of the sharp lower bound below.

Choose any $d$ independent balanced prime directions as in the [grid census](HelixCensus.md). Count distinct infinite grids once each at height $2N$, with $N>0$. A circle or a diamond means the residual difference is positive or negative. A square means the two ellipse counts agree everywhere. The [residual sign](HelixShade.lean) can be recovered from the grid, including when the first difference vanishes. Write

$$
G_d(N)=\#\text{circles}-\#\text{diamonds},\qquad Q_d(N)=\#\text{squares}.
$$

## How far ahead are the circles?

For every $d\ge1$ the [threefold bound](HelixTriple.lean) is

$$
G_d(N)\ \ge\ Q_{d-1}(3N)
=\prod_{p^k\parallel N}\binom{k+d-1}{d-1}\ \ge 1.
$$

[Equality in the first comparison](HelixSharp.lean) holds exactly when $N$ is squarefree and every prime dividing it is $2\bmod 3$. This includes $N=1$. The lower-dimensional grid may use any eligible list of $d-1$ axes. Its count depends only on the dimension and the height.

| Height | Axes | Circles | Diamonds | Difference | Squares on one fewer axis at triple height |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 3 | 17 | 8 | 9 | 9 |
| 108 | 3 | 80 | 20 | 60 | 30 |

At 20 the half-height $10=2\cdot5$ meets both conditions. At 108 the half-height $54=2\cdot3^3$ fails them. The 30 squares in the last column live at height 324 on two axes. The [ring](HelixColorPi.md) itself has 40 squares.

## The arithmetic behind the margin

The residual at dimension zero is $2b\chi_3(c)$ with $bc=N$ and $\chi_3(c)=0,1,-1$ for residues $0,1,2$ modulo three. Different nonzero choices give distinct residuals. Repeated zeros collapse to one square, which contributes nothing to the signed count. [Removing a direction](HelixTint.lean) preserves the residual. Hence the [two counting rules](HelixExcess.lean) are

$$
G_0(N)=\sum_{c\mid N}\chi_3(c),\qquad
G_{d+1}(N)=\sum_{t\mid N}G_d(t).
$$

The [local factors](HelixBias.lean) of $G_0$ at $p^k$ are $1$ for $p=3$, $k+1$ for $p\equiv1\bmod3$, and $1$ or $0$ for $p\equiv2\bmod3$ according as $k$ is even or odd. They are all nonnegative. Thus the only base ties occur when a prime of the last kind has odd exponent.

After $d$ divisor sums, the contribution of $G_0(1)=1$ alone counts the ordered factorizations of $N$ into $d$ positive integers. Distribute each prime exponent among those slots to get the [binomial product](HelixFloor.lean). This is also the count of squares with one fewer axis at triple height. Every divisor $t>1$ of $N$ has zero base contribution precisely in the equality case. A repeated prime contributes at its square, and a prime outside the permitted residue class already contributes at the prime itself. This proves the [strict advantage](HelixMajority.lean) for all positive dimensions.

## Recovering the sign of a turn

Keep the **same** $d$ directions this time. The [finite identity](HelixDecode.lean) is

$$
G_d(N)=\sum_{t\mid N}\chi_3(t)\,Q_d(3N/t).
$$

Since $Q_d(3)=1$, subtract the terms for proper divisors to read $\chi_3(N)$. This is triangular in increasing $N$. At prime half-heights $p$ only one subtraction remains.

$$
\boxed{G_d(p)-Q_d(3p)=\chi_3(p)}
$$

| Prime half-height $p$ | $G_3(p)$ | $Q_3(3p)$ | Recovered turn |
| ---: | ---: | ---: | ---: |
| 3 | 4 | 4 | 0 |
| 5 | 3 | 4 | −1 |
| 7 | 5 | 4 | +1 |

The turn here is a residue class of the half-height. It is distinct from the Frobenius class of a prime represented by an ellipse.

## The Dirichlet series

The [turn character](HelixThird.lean) is nonprincipal modulo three. Summing the divisor rules on $\Re s>1$ gives the [signed counting series](HelixSignSeries.lean)

$$
\mathcal G_d(s)=\sum_{N\ge1}G_d(N)N^{-s}
   =L(s,\chi_3)\zeta(s)^{d+1}.
$$

The continued formulas satisfy $\mathcal G_d(s)=3^s L(s,\chi_3)\mathcal Q_d(s)$, where $\mathcal Q_d(s)=3^{-s}\zeta(s)^{d+1}$ is the series for the squares. This product identity avoids division at shared zeros. Away from the pole at 1 the order of vanishing of $\mathcal G_d$ is the sum of the orders of $L(s,\chi_3)$ and $\mathcal Q_d$, including at a common zero. The identity makes no assumption about where those zeros lie.

The [Lean scope](../../../lean437/scopes/helix-sign.json) includes the finite and analytic results. [The enumeration](../prime-lists/helix_census.py) reconstructs the turns at 720 dimension and height pairs. These are counts across grids at fixed height. Liu's bound concerns a signed sum over primes in moving intervals.

[Fixing the amplitude](HelixBands.md) turns the two sign counts into the corresponding counts with one fewer axis. The same calculation explains what happens when we sum the cubes.
