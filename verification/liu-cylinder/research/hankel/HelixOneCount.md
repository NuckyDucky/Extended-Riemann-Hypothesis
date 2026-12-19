# Can one ellipse count identify the whole grid?

Three grids open at $(80,70)$ and stay together through [every doubling](HelixVisibleFace.md). Multiply each start by $2^{21}3^{12}29^3$. Counting on the first ellipse alone now gives **11,100**, **5,980** or **6,940**. The second ellipse gives **11,090**, **5,970** or **6,930**. Each number tells us which grid we have.

There are 125 visible grids at this height. The same location works for every one of them. What makes this possible is that a whole turn preserves the signed color while changing the height.

## One location chosen in advance

For an integer start $n>0$ let $A(n),B(n)$ count integer solutions of $x^2+xy+6y^2=n$ and $2x^2+xy+3y^2=n$, respectively. A grid records both counts after multiplication by every product of nonnegative powers of $d$ distinct [balanced primes](HelixCensus.md). Two starts representing the same grid count once. We call a grid **visible** when the opening difference and the difference after removing all axis factors are both nonzero. The first condition already implies the second by the product formula.

Choose a finite family of $q$ distinct visible grids.

* At a common starting height, choose any number of directions, including just one.
* If heights vary, take at least two directions. A finite upper bound on the starting height suffices to give a [finite family](HelixBounded.lean).

**Pick either ellipse. There is a single offset where its count identifies the entire grid.** We choose the offset before seeing the unknown grid. For each axis the exponent can be taken as $3z_i$ with

$$
0 \le z_i \le \binom q2.
$$

The offset can depend on the candidate family and the chosen ellipse. [Lean proves the two choices separately](HelixOneCount.lean). At height 220 the same offset works for both. The bound controls exponents, so the resulting integer multiplier can be large.

## How a square tells us the scale

Write $M=A+2B$ for height, $D=A-B$ for color and $x_i$ for one more than the starting exponent of prime $i$. Let $z$ count whole turns, so one step in $z_i$ multiplies the start by the cube of that prime. The [turn identities](HelixTurnLines.lean) give

$$
M(z)=a\prod_i(x_i+3z_i),\qquad D(z)=D(0)
$$

for a positive integer $a$. Pick $F=M+cD$ with $c\ne0$. At $c=2$ this reads $3A$ and at $c=-1$ it reads $3B$. Write $\Delta_i F(z)=F(z+e_i)-F(z)$. Then

$$
x_i\Delta_i F(0)=3M(0),\qquad
x_i\Delta_j\Delta_i F(0)=3\Delta_j F(0)\quad(i\ne j).
$$

With known height the first formula gives every $x_i$. With unknown height a single square gives one $x_i$ by the second formula. Its right hand side is positive. The first formula then recovers the height. The opening scalar now gives the signed difference, and the [face recovery theorem](HelixVisibleFace.md) determines the full grid, including partial turns.

This proves that distinct grids have different **functions** $F$ on the lattice of whole turns. The next argument makes one location work for all of them.

## Avoiding all ties at once

Each scalar is [affine along any one axis](HelixAffine.lean) when the other coordinates are fixed. Give each pair of grids a witness, a location where the two scalars differ. These witnesses can start in different places.

1. Pick an axis. Keep the other coordinates of each witness fixed for now.
2. For each pair, at most one value of the selected coordinate can cause equality. Agreement at two values would give agreement along that entire line, contradicting its witness.
3. There are $\binom q2$ pairs. Among the integers from zero through $\binom q2$ at least one avoids every tie. Move all witnesses to that value on the chosen axis.
4. Repeat on each remaining axis, keeping the coordinates already fixed. At the end the witnesses coincide.

[Choosing a common location](HelixAvoidMany.lean) uses just this line property and the finite list of comparisons. [Counting the pairs](HelixChoose.lean) gives the stated bound.

## Where the second direction matters

Keep only the doubling axis, allow starting heights through 10, and use starts $1,2,8,16$. They have $x=1,2,4,5$. After $j$ doublings their heights are $2(x+j)$ and their signed differences are $2\chi(x+j)$. Here $\chi$ takes values $0,1,-1$ on residues $0,1,2$ modulo three. All four openings are visible.

| Number of doublings | A tie on the first ellipse | A tie on the second ellipse |
| --- | --- | --- |
| $j\equiv0\pmod3$ | Starts 1 and 16 | Starts 2 and 8 |
| $j\equiv1,2\pmod3$ | Starts 2 and 8 | Starts 1 and 2 |

[Lean checks every offset](HelixSingleCollisions.lean), including partial turns. Thus a finite upper bound on height cannot replace a known height in the one-axis statement.

## The shortest visit at height 220

For the axes $2,3,29$ the [integer calculation](../prime-lists/helix_census.py) enumerates all 9,139 nonnegative exponent triples of total degree at most 36. Among them only the six permutations of $(21,12,3)$ distinguish all 125 visible grids using a pair of counts. At those six locations either individual count works. With the opening pair supplied as well, the first successful second visits are the permutations of $(12,4,3)$ at total degree 19.

These minima come from enumeration of the [ordered factorizations](HelixSlots.md). The Lean theorem proves existence and the general bound. The optimization here counts steps, giving each axis the same cost.

[Lean scope](../../../lean437/scopes/helix-one-count.json) · [Mixed differences](HelixThreeRise.lean) · [Recovering the height](HelixSample.lean) · [The earlier unrestricted measurement problem](HelixReadings.md)

[Which ellipse gave us the number?](HelixUnlabelled.md) When we lose the ellipse label, moving a single factor of two explains all 25 ties among the 250 labelled readings at height 220.
