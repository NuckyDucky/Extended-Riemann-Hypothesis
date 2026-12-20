# Five marks on one spoke

In the [ring at height 108](../../../../site/widgets/helix-census/index.html), select **At the start**. Just five marks escape a tie. All five sit together. Select **Residual** without moving the pointer. Now 100 marks have a sign, and the majority has changed sides.

Each mark stands for a different infinite grid of ellipse counts along powers of 2, 3 and 29. A grid gets one vote regardless of how many integers produce it. The switch changes the measurement, keeping the grid fixed.

| Difference at the start | Positive residual | Negative residual | Zero residual |
| --- | ---: | ---: | ---: |
| $+108$ | 1 | 0 | 0 |
| $-54$ | 3 | 1 | 0 |
| $0$ | 76 | 19 | 40 |
| Total | 80 | 20 | 40 |

For example, the row $(2,1,1,27)$ with residual $+54$ gives $-54$ at the start. Its first entry contributes a minus sign. At the next doubling it contributes zero, and at the following doubling it contributes a plus sign. The other two entries stay at one.

## Why just one spoke?

In the [word construction](HelixColorPi.md), a star multiplies an entry by three. A divider moves to the next entry. If a star occurs before the last divider, at least one prime coordinate is a multiple of three. Its [turn](HelixOrigin.lean) kills the initial difference.

The only surviving full word is `|||***`. Its opposite `***|||` shares the same spoke. The four circles and single diamond of the first word give exactly the five nonzero readings. The [last run](HelixLastRun.lean), [sign computation](HelixOneWord.lean) and [one-spoke theorem](HelixOneSpoke.lean) work in every positive dimension $d$ at height $4\cdot3^d$. In Lean, the shorter spoke address omits the final star. The choice of half restores it or takes the opposite word.

## Measuring the origin

Use the [grid coordinates](HelixCensus.md) at positive half-height $N$. Let $w=\prod_{i=1}^d x_i$ with $x_i$ one more than the selected prime exponent. Write $N=wbc$, and let $\chi$ take the values $0,1,-1$ on residues $0,1,2$ modulo three. The residual $z$ and the first ellipse difference $D_0=A-B$ satisfy

$$
z=2b\chi(c),\qquad D_0=\chi(w)z=2b\chi(wc).
$$

Fix $N=bT$ with $3\nmid T$. Exactly $\tau_{d+1}(T)$ grids have first reading $2b\chi(T)$. Here $\tau_r(T)$ counts ordered factorizations into $r$ positive factors. Indeed, the magnitude determines $b$, and $x_1\cdots x_d c=T$ leaves exactly those factorizations. [Lean's count](HelixStart.lean) uses the equivalent number of permanently tied grids at half-height $3T$.

For $N=2\cdot3^k$ only $T=1,2$ survive. There is **one** positive reading $4\cdot3^k$ and there are **$d+1$** negative readings $-2\cdot3^k$. The [residual counts](HelixReversal.lean) exchange the two populations and multiply each by $\binom{d+k}{d}$. The table also shows why a claim about these populations cannot prescribe the sign of an individual grid.

## Exchanging the two series

Let $R_d(N)$ count positive starts minus negative starts, and let $G_d(N)$ be the [residual excess](HelixSign.md). At dimension zero they coincide. Adding an axis gives two different [divisor sums](HelixOriginStep.lean)

$$
R_{d+1}(N)=\sum_{t\mid N}\chi(t)R_d(N/t),\qquad
G_{d+1}(N)=\sum_{t\mid N}G_d(N/t).
$$

Each new axis contributes an $L$-factor to the first series and a zeta factor to the second. On $\Re s>1$ their Dirichlet series are

$$
\mathcal R_d(s)=\zeta(s)L(s,\chi)^{d+1},\qquad
\mathcal G_d(s)=L(s,\chi)\zeta(s)^{d+1}.
$$

The [product and order formulas](HelixTranspose.lean) give $\mathcal R_d\mathcal G_d=(\zeta L)^{d+2}$ for the continued expressions. Away from $s=1$, the order of $\mathcal R_d$ is the order of $\zeta$ plus $d+1$ times the order of $L$. This includes shared zeros, without assuming where the zeros occur.

The [Lean scope](../../../lean437/scopes/helix-origin.json) covers the count, spoke and series. The [enumeration](../prime-lists/helix_census.py) independently checks 720 initial distributions.

[The rule for every height](HelixRedistribution.md) explains when the two columns exchange and gives the exact multiplier.
