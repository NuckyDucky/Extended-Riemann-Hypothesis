# How many grids have the same opening?

[Explore all 125 grids at height 220](../../../../site/widgets/helix-slots/index.html). The first two start together. Try a step along the prime 3 and then switch to the prime 2.

For $n>0$ let $A(n)$ and $B(n)$ count all integer solutions of

$$
x^2+xy+6y^2=n,\qquad 2x^2+xy+3y^2=n
$$

respectively. A grid records both counts after multiplying $n$ by arbitrary nonnegative powers of the selected primes. Its opening is $(A(n),B(n))$. Count distinct **whole grids** once, even if several integers produce the same grid.

| Start $n$ | Opening | At $3n$ | Residual difference |
| ---: | ---: | ---: | ---: |
| 161,306,309,632 | (80, 70) | (140, 150) | −10 |
| 37,224,532,992 | (80, 70) | (110, 110) | +10 |

Here the axes are $2,3,29$. The starts are $2^{10}59^4\cdot 13$ and $2^{10}59^4\cdot 3$. The residual difference means $A-B$ after removing all three axis primes. The [integer check](../prime-lists/helix_census.py) counts the lattice points directly for the starts, the first tripling, and both stripped integers.

## Two extra places for factors

Choose $d$ distinct [balanced prime axes](HelixCensus.md). Fix the initial height $A+2B=2N$. Write $N=3^k m$ with $3\nmid m$. Restrict attention to the grids on which [both signs](HelixReversals.md) are nonzero.

**Each such grid corresponds to exactly one ordered factorization**

$$
m=c\,b\,x_1\cdots x_d,\qquad c,b,x_i\in\mathbb N_{>0}.
$$

The [bijection](HelixSlotGrid.lean) is with complete grids, so it includes existence of an integer realizing every assignment. The axis entries are one more than the exponents of the chosen primes in the starting integer. The two extra entries govern the sign and the magnitude of the residual.

Let $\chi$ have values $0,1,-1$ on residues $0,1,2$ modulo three. At the opening put $D=A-B$ and let $Z$ denote the residual. The [signed readings](HelixSlotSigns.lean) are

$$
Z=2\cdot 3^k b\,\chi(c),\qquad D=2\cdot 3^k b\,\chi(m)\chi(b).
$$

Indeed the mark has the form $(x_1,\ldots,x_d; 2b'\chi(c))$ where $b'c\prod_i x_i=N$. Nonvanishing forces all factors of three into $b'$, so $b'=3^k b$. The product of the axis signs converts $Z$ into $D$. Since $\chi(b)^2=1$, the formula follows. The [inverse](HelixSlots.lean) recovers $b$ from the absolute difference and $c$ from the remaining product. [Every permutation](HelixSlotPerm.lean) of the $d+2$ places gives another parametrization of the same family.

At any offset $(j_1,\ldots,j_d)$ replace $x_i$ by $x_i+j_i$. Height and difference become $2\cdot3^k bc\prod_i(x_i+j_i)$ and $Z\prod_i\chi(x_i+j_i)$. The two example tuples are $(2,5,11,1,1)$ and $(1,5,11,2,1)$. Swapping $c$ with the entry of the 3-axis leaves $b$ fixed and reverses $Z$. For any number of doublings, the two swapped entries still contribute the same product and product of signs.

## Exactly what the opening retains

At fixed height, $D$ determines the pair since $A=(2N+2D)/3$ and $B=(2N-D)/3$. Thus [equal openings mean exactly equal values of $b$](HelixSlotStart.lean). In particular

* [The number of openings](HelixOpenings.lean) is the number of positive divisors of $m$, independent of dimension.
* [The number of grids at the opening indexed by $b$](HelixOpeningCount.lean) is $\tau_{d+1}(m/b)$, the number of ways to put the remaining product into $d+1$ [ordered places](HelixAssignments.lean).

For $m=110=2\cdot5\cdot11$ with three axes, each of the three primes has five possible places. No starting difference vanishes here. The $5^3$ grids split as follows.

| Scale $b$ | 1 | 2 | 5 | 10 | 11 | 22 | 55 | 110 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Opening | (72, 74) | (76, 72) | (80, 70) | (60, 80) | (88, 66) | (44, 88) | (0, 110) | (220, 0) |
| Grids | 64 | 16 | 16 | 4 | 16 | 4 | 4 | 1 |

For example, fixing $b=5$ leaves independent choices of four places each for 2 and 11. That gives $4^2=16$. Selecting just the first pair collapses all sixteen to the same point.

[Lean scope](../../../lean437/scopes/helix-slots.json) · [Proof of surjectivity](HelixSlotsOnto.lean) · [Finite tests](../prime-lists/helix_census.py) for 17,418 readable grids across 600 dimension and half-height choices.

[Which directions do we need to watch?](HelixVisibleFace.md) A single doubling cuts the sixteen possibilities down to three in this example. Every further doubling keeps those three together.
