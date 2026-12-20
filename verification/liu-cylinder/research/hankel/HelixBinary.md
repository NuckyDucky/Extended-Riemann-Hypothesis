# When a single step is enough

Six visits, twenty independent prime axes, one ellipse. At each visit, multiply the starting integer by the product of the ten indicated primes. Never use a prime twice in the same visit. Use the same ellipse throughout, even if you do not know which one you have.

At height $A+2B=12$, these six counts determine **every future count on that ellipse** at any nonnegative exponent vector on the same axes. The visits are the [bar labels from the three-axis grids](HelixPaintBijection.md). They attain the largest possible dimension for six fixed scalar observations. Different starting integers can still give the same entire count function.

## Decode a reading

Take the first count sequence from the [two-column example](HelixPaintBijection.md). Multiply each entry by three. Each resulting number lies in a short band around a multiple of $2^{10}=1024$.

| Visit | Count | Three times the count | Band center | Remainder | Product on selected axes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 3,072 | 9,216 | 9 × 1,024 | 0 | 2 |
| 2 | 2,732 | 8,196 | 8 × 1,024 | 4 | 3 |
| 3 | 2,048 | 6,144 | 6 × 1,024 | 0 | 6 |
| 4 | 4,096 | 12,288 | 12 × 1,024 | 0 | 1 |
| 5 | 3,072 | 9,216 | 9 × 1,024 | 0 | 2 |
| 6 | 2,732 | 8,196 | 8 × 1,024 | 4 | 3 |

Read down the last column. The factor **2** occurs on visits **1, 3, 5**. The factor **3** occurs on **2, 3, 6**. Those are exactly the two axis labels. Visit 2 supplies the signed coefficient $+4$. On the other ellipse its count would be 2,730 and the coefficient would be $-2$.

## Why four switches suffice

Write $x_i=1+v_{p_i}(n)$ and $W=\prod_i x_i$. The [scalar model](HelixAllTraces.lean) gives $W\mid 6$ and

$$
3f(e) = \frac{12}{W}\prod_i(x_i+e_i)
       + u\,\chi\!\left(\prod_i(x_i+e_i)\right),
\qquad |u|W\le 24.
$$

Here $\chi$ is 0, 1 or $-1$ according to residues 0, 1 or 2 modulo 3. For a binary visit let $S=\{i:e_i=1\}$, $R=2^{|S|}$ and $P=\prod_{i\in S}x_i$. The [mass calculation](HelixBinaryMass.lean) and [color bound](HelixColorBound.lean) give $3f(e)=Rb+v$ with the following possibilities.

| $P$ | Selected factors larger than 1 | $b$ | Bound on $\lvert v\rvert$ |
| ---: | --- | ---: | ---: |
| 1 | None | 12 | 24 |
| 2 | 2 | 9 | 0 |
| 3 | 3 | 8 | 8 |
| 6 | 6 | 7 | 4 |
| 6 | 2 and 3 | 6 | 4 |

When $P=2$ the step changes 2 to 3, forcing a zero color. Once $R\ge16$ the [bands for different products are disjoint](HelixBinaryBands.lean). Since $W$ divides the squarefree number 6, each prime factor occurs on at most one axis. Its visits therefore [identify that axis](HelixLocateFactors.lean). If it never occurs, it belongs to no axis. The labels are nonempty and pairwise incomparable. This also guarantees a visit with nonzero $\chi$, giving $u$ after subtracting the mass term. This is [binary_exact](HelixBinaryExact.lean).

## What changes at five visits

Write $C_m=\binom{m}{\lfloor m/2\rfloor}$. For every $m\ge5$ the [middle layer](HelixUnturned.lean) attains $C_m$ axes at height 12 by literal bits. Each row selects at least $m-1$ axes. With five visits each row selects exactly four.

There is a stronger statement. Suppose any schedule of $m$ visits separates the scalar functions on $d\ge C_{m-1}+4$ independent axes at height 12. Then **reduce all its exponents modulo 3**. Only zeros and ones remain, and it still separates the functions. This applies at capacity for all $m\ge5$.

1. [Build incomparable labels](HelixVisitSets.lean) from the schedule. On a row, axes sharing one bit still have incomparable labels after we remove that row. [Sperner's bound](HelixRowBounds.lean) puts at most $C_{m-1}$ axes on either side. At least four lie on each side.
2. An exponent with residue 2 would make the construction mark just one axis on that visit. This contradicts the row bound. The [binary rows](HelixStripTurns.lean) are exactly the residues of the original exponents.
3. The band calculation now applies. In this range a binary plan succeeds [if and only if](HelixBinaryCapacity.lean) its axis labels are pairwise incomparable and distinct.

The argument preserves the ability to determine the function. The actual counts at a shortened visit can change. The theorem concerns fixed observations on a finite set of prime axes. It gives no estimate for the signed prime sum over increasing windows.

## Check it

The [Lean scope](../../../lean437/scopes/helix-binary.json) checks the argument. The independent [integer decoder](../prime-lists/helix_census.py) recovers all 264, 924 and 2,664 scalar functions for the full five-, six- and seven-visit layers. It reads the bands from the observed counts without searching the list of functions.

At four visits, six axes require [exactly two complete turns](HelixTwoTurns.md). The colors return to their starting values, but the counts separate all 112 possibilities.
