# A lower-dimensional grid inside every amplitude

At height 108 with three prime directions the [ring](../../../../site/widgets/helix-census/index.html) has 100 marks with nonzero residual. Group them by the absolute difference left after stripping the three prime powers. The positive marks outnumber the negative ones **at every amplitude**.

| Absolute difference | 2 | 4 | 6 | 12 | 18 | 36 | 54 | 108 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Positive | 30 | 10 | 18 | 6 | 9 | 3 | 3 | 1 |
| Negative | 10 | 0 | 6 | 0 | 3 | 0 | 1 | 0 |

There is a reason for the repeated ratios. Look at the column for 6. Its two counts, 18 and 6, are the **entire** positive and negative populations at height 36 with one prime direction removed.

## The correspondence

Fix $d+1$ distinct independent balanced primes, as in the [census](HelixCensus.md). Count each infinite grid once. Let $z$ be its signed residual. For $b,T>0$ put $N=bT$. The [fold](HelixFold.lean) gives the [two exact counts](HelixBand.lean), for $\varepsilon=\pm1$,

$$
\#\{g\text{ at height }2N\colon z(g)=2b\varepsilon\}
=
\#\{g'\text{ at height }2T\text{ on the last }d\text{ axes}\colon
  \varepsilon z(g')>0\}.
$$

To see the map, write $\chi(1),\chi(2),\chi(0)=1,-1,0$ on residues modulo three. A grid on the left has positive parameters with

$$
x_0 x_1\cdots x_d\, b c = bT,\qquad \chi(c)=\varepsilon.
$$

Remove $x_0$ from the row and put it in the residual, giving $2x_0\varepsilon$. The remaining equation is $x_1\cdots x_d\,x_0c=T$. In reverse, halve the absolute residual to recover $x_0$ and restore $2b\varepsilon$. Nonzero colors guarantee that the removed factor can be recovered without ambiguity.

The column difference is therefore $G_d(T)$, the [sign excess](HelixSign.md) one dimension down. With at least two original axes this is strictly positive. With a single axis the two counts tie exactly when some prime congruent to 2 modulo 3 has odd exponent in $T$.

## Every positive integer moment

Even without any axes, the [sum of powers](HelixReadSum.lean) at fixed height satisfies

$$
\sum_g z(g)^j
=2^j\sum_{x_1\cdots x_d b c=N} b^j\chi(c)^j > 0
\qquad (j\ge1).
$$

The [formula](HelixMoment.lean) counts each nonzero grid once. Different representations of a zero residual contribute zero. For the strict inequality let $C_j(n)=\sum_{bc=n} b^j\chi(c)^j$. This function is multiplicative. At prime powers,

$$
C_j(1)=1,\qquad C_j(p^{a+1})=p^j C_j(p^a)+\chi(p^{a+1})^j.
$$

The multiplier is at least two and the last term is at least $-1$, so the [recurrence](HelixMomentPos.lean) stays at or above one. Summing over the remaining coordinates preserves positivity.

At height 20 with no axes the residuals are $20,-10,-4,2$. The sign count ties, yet their sum is 8 and their cubes sum to 6,944. On the three-axis ring the first three sums are 656, 33,152 and 1,763,360.

The [Lean scope](../../../lean437/scopes/helix-bands.json) covers the correspondence and moment proofs. The [finite tests](../prime-lists/helix_census.py) compare 2,984 amplitude pairs and 3,600 moments. They enumerate grids at fixed height, with no weighting by how often their starting integers occur.

[Reading those same grids at the start](HelixOrigin.md) leaves only five visible signs on one spoke of the ring at height 108. The initial majority reverses.
