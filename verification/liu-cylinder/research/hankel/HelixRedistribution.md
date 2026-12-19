# Predicting the majority from the height

Take any positive height $2N$ of the [helix census](HelixCensus.md) with at least one independent balanced prime direction. Remove every factor of three from $N$ and call what remains $m$. The starting sign that occurs more often is positive for $m\equiv 1\pmod 3$ and negative for $m\equiv 2\pmod 3$. This comparison counts distinct grids once each and leaves out ties.

For height 108, the half-height is $54=3^3\cdot2$. The reduced number is 2, so the initial majority must be negative. At height 54 the reduced number is 1, and the initial majority must be positive. In the [residual reading](HelixSign.md), positive grids win at both heights.

## A formula for both counts

Write $N=3^k m$ with $3\nmid m$, set $B=\binom{d+k}{d}$, and let $\chi$ be the nonprincipal character modulo three. For $e=\pm1$ write $R_d^e$ for the number of [initial readings](HelixOrigin.md) with sign $e$, and $G_d^e$ for the number of residuals with sign $e$. The [redistribution theorem](HelixRedistribution.lean) gives

$$
G_d^{\chi(m)e}(N)=B R_d^e(N).
$$

The sign $\chi(m)$ tells us when to exchange the two columns. The power of three controls the multiplier. The [reduced identity](HelixInitialLaw.lean) gives the initial counts directly as $R_d^{\chi(m)e}(N)=G_d^e(m)$. The strict majority follows from the residual inequality at $m$. Both count identities also hold in dimension zero, where ties between the two populations are possible.

For three directions the first two columns below are counts at the start, the last two are residual counts.

| Height | $m$ | $B$ | Initial $+$ | Initial $-$ | Residual $+$ | Residual $-$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2 | 1 | 1 | 4 | 4 | 1 |
| 12 | 2 | 4 | 1 | 4 | 16 | 4 |
| 36 | 2 | 10 | 1 | 4 | 40 | 10 |
| 108 | 2 | 20 | 1 | 4 | 80 | 20 |

A grid with zero residual stays tied at the start. Hence exactly $(B-1)(R_d^++R_d^-)$ grids have a hidden nonzero residual. This gives $19\cdot5=95$ on the [ring](../../../../site/widgets/helix-census/index.html).

## Why the exchange happens

Let $\tau_r(t)$ count ordered factorizations into $r$ positive factors. Grouping by [signed divisors](HelixSignDivisors.lean) gives the two [counting formulas](HelixSignSums.lean)

$$
R_d^e(N)=\sum_{\substack{t\mid N\\\chi(t)=e}}\tau_{d+1}(t),\qquad
G_d^e(N)=\sum_{\substack{t\mid N\\\chi(t)=e}}\tau_{d+1}(N/t).
$$

The eligible divisors all divide $m$. The [complement map](HelixComplementSign.lean) sends $t$ to $m/t$, with $\chi(m/t)=\chi(m)\chi(t)$. Its term in the second sum is $\tau_{d+1}(3^k t)$. There are $B$ ways of distributing the $k$ copies of three among $d+1$ factors, independently of the factors of $t$. This proves the exchange.

These formulas give the two totals. To see which individual grids reverse their signs we must keep the two readings paired.

The [Lean scope](../../../lean437/scopes/helix-redistribution.json) contains the proof. The [finite tests](../prime-lists/helix_census.py) compare the two counts at 1,080 pairs of dimension and height.

[Pair the readings on each grid](HelixReversals.md) to see why reversals can first win at three axes.
