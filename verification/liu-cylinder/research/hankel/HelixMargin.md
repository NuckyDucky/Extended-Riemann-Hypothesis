# How close can a reversal be?

At height 220, take the sign of the difference between the two ellipse counts. Compare it with the sign after stripping off the chosen prime axes. Each distinct grid on which both signs can be read counts once. At three axes, moving one grid from one column to the other would change the winner.

| Axes | Both signs readable | Agreements | Reversals | Difference |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 125 | 62 | 63 | −1 |
| 4 | 216 | 104 | 112 | −8 |
| 5 | 343 | 158 | 185 | −27 |

The cubes in this table come from the three prime factors of the half-height $110=2\cdot5\cdot11$. Here is the general pattern.

## Exactly one grid apart

Use the [same two readings](HelixReversals.md) on $d\ge3$ distinct balanced prime axes. Write the height as $2N$ with $N=3^k m$ and $3\nmid m$. The [one-grid theorem](HelixMargin.lean) gives the complete list of cases.

* For $d=3$, every prime dividing $m$ must occur once and be congruent to $2$ modulo $3$. This includes $m=1$.
* For $d\ge4$, the only possibility is $m=1$. A single grid has two readable signs, and they agree.

For three axes, multiply the reduced half-height by a new prime congruent to $2$ modulo $3$. As long as the first condition holds, the number of readable grids grows fivefold and the majority flips. The margin stays at one. Multiplying the half-height by three leaves both columns unchanged. It can add grids whose starting difference vanishes.

## Two powers determine both counts

Write $A$ and $R$ for the two columns and $F_d=A-R$. Let $\tau_j(m)$ count ordered lists of $j$ positive integers whose product is $m$. For $d\ge3$ the [population](HelixVisible.lean) and [sharp bound](HelixPairEquality.lean) are

$$
A+R=\tau_{d+2}(m),\qquad |F_d|\ge\tau_{d-2}(m).
$$

Equality in the bound holds exactly under the first condition above, in **every** dimension $d\ge3$. If $m$ then has $r$ prime factors, [the two powers](HelixThinPowers.lean) are

$$
A+R=(d+2)^r,\qquad A-R=(2-d)^r.
$$

Each prime can go into any one of the ordered factors. For the signed count, two slots retain the sign and $d$ reverse it. The sign of the difference is $(-1)^r$. Adding and subtracting gives the table.

### Why the lower bound is sharp

Let $G_j$ be the [residual sign excess](HelixSign.md) and let $\chi$ take the values $0,1,-1$ on the three residue classes modulo three in that order. The [divisor identity](HelixPairProduct.lean) gives

$$
\chi(m)F_d(N)
 =\sum_{t\mid m}G_0(t)\,G_{d-2}(m/t)
 \ge G_{d-2}(m)\ge\tau_{d-2}(m).
$$

The first inequality keeps the term at $t=1$. Every second factor is positive. For a prime $p\equiv1\pmod3$ the term at $t=p$ contributes since $G_0(p)=2$. For $p\equiv2\pmod3$ a repeated factor contributes at $t=p^2$ since $G_0(p^2)=1$. If neither occurs, every divisor greater than one has zero first factor. The remaining term attains its lower bound. Finally, $\tau_1(m)=1$ for all $m$, whereas $\tau_j(m)>1$ for $j\ge2$ and $m>1$. This is the change between three and four axes.

The [Lean scope](../../../lean437/scopes/helix-margin.json) ends at the two cardinalities of sets of grids. The [finite check](../prime-lists/helix_census.py) enumerates all grids for $3\le d\le5$ and $1\le N\le216$. Of the 648 cases, 234 attain the bound and 88 have a margin of one.

[How many grids have the same opening?](HelixSlots.md) identifies the two hidden factors and counts all the grids at each opening.
