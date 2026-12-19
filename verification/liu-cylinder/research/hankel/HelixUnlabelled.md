# Which ellipse gave us the number?

The two [original starts](HelixTorus.md), 468 and 2,124, open at the same pair of counts. Doubling alone or tripling alone leaves them indistinguishable. Take one of each and the two pairs separate.

| Multiplier | Counts from 468 | Counts from 2,124 |
| ---: | ---: | ---: |
| 1 | (**12**, 12) | (12, **12**) |
| 6 | (**20**, 22) | (24, **20**) |
| 13 | (**18**, 18) | (24, **24**) |
| 59 | (**24**, 24) | (18, **18**) |

Look at the bold numbers. We read the first ellipse from 468 and the second from 2,124. Those two numbers **agree after every sequence of steps along 2, 3 and 29**, including the mixed step that originally separated the pairs. Introducing 13 or 59 breaks the tie.

Here $A(n)$ and $B(n)$ count integer points on $x^2+xy+6y^2=n$ and $2x^2+xy+3y^2=n$. The table is an example about actual integers. The classification below concerns all [visible grids](HelixSlots.md) at a fixed positive height. The example starts with both signs hidden, so we give a separate direct proof for it.

## The two probes recover the original counts

For a balanced prime $q$ and a principal prime $p$ put

$$
G(n)=A(qn)-B(pn).
$$

In the [two transfer rules](EllipseForms.lean) both counts would give $2B(n)$ before correcting for points counted twice. Their difference is exactly the difference of those two corrections. For distinct $q,p$ and $n$ divisible by neither, [Lean proves](HelixCrossGap.lean)

$$
G(n)=0,\qquad G(qn)=-A(n),\qquad G(pn)=B(n).
$$

Hence $2G(pn)-G(qn)=A(n)+2B(n)$. If that height is nonzero, at least one probe sees a difference. No bound or limiting statement enters the argument.

Take $q=13$ and $p=59$. The second form takes value 13 at $(2,1)$ and the first takes value 59 at $(5,2)$. With $n=36$ the two returned differences are $-6$ and $6$. Every product of 2, 3 and 29 keeps $36$ free of 13 and 59. This explains both the agreement along the whole grid and the last two lines of the table.

## When knowing the ellipse matters

Fix any number $d$ of distinct balanced axes. A visible grid has height $M=A+2B=2\cdot3^k m$ with $3\nmid m$, and the [ordered slots](HelixSlotGrid.lean)

$$
v=(c,b,x_1,\ldots,x_d),\qquad cb\prod_i x_i=m.
$$

The two lifts below double the starting height. Write $x$ for the list of axis entries. The entries in the right column hold **at every offset**, where $(A,B)$ is the reading on the original grid at that offset.

| Grid at twice the height | New pair |
| --- | --- |
| $L_A(v)=(c,2b,x)$ | $(2A,2B)$ |
| $L_B(v)=(2c,b,x)$ | $(2B,A+B)$ |

Indeed $M$ doubles either way. The difference $D=A-B$ doubles in the first row and changes sign in the second, since the character modulo three takes the value $-1$ at 2. This proves the [lifting formulas](HelixLiftValues.lean). Both original readings can now be compared using just the first ellipse at twice the height.

The [one-count theorem](HelixOneCount.md) distinguishes distinct visible grids at this new height with one suitably chosen measurement. Two original labelled readings therefore agree **as functions of all offsets** exactly when their lifted slots agree. In particular, the [complete list of ties](HelixBlindOffset.lean) between different labels is

$$
\boxed{A_{(2c,b,x)}(j)=B_{(c,2b,x)}(j)\quad\text{for every }j.}
$$

Each ellipse separately gives distinct functions. If $m$ is odd, one number at the chosen location reveals both the grid and which ellipse was used. If $m$ is even, the displayed ties are the only ambiguities left even with the entire walk available. This assumes one fixed ellipse supplies a given function.

## Exactly 225 at height 220

Let $V(m)=\tau_{d+2}(m)$ count ordered factorizations into $d+2$ positive factors. There are $2V(m)$ labelled readings. Each tie comes from a unique assignment of $m/2$, by removing the displayed 2. The [overlap](HelixLabelOverlap.lean) and [function count](HelixTraceTally.lean) give

$$
U(m)=2V(m)-\begin{cases}
V(m/2)&2\mid m,\\
0&2\nmid m.
\end{cases}
$$

For three axes and $m=110=2\cdot5\cdot11$, each prime can go into any of five slots. There are $5^3=125$ grids, $5^2=25$ ties, and $250-25=225$ distinct functions. [Lean checks these numbers](HelixTracePopulation.lean) for **every** $k\ge0$. The height runs through 220, 660, 1,980 and so on.

[One location](HelixUnlabelled.lean) chosen before observing the unknown reading separates all $U$ functions. The exponents can be taken as $3z_i$ with $0\le z_i\le\binom U2$. For the [125-grid example](../../../../site/widgets/helix-slots/index.html), the [finite calculation](../prime-lists/helix_census.py) checks that all six permutations of $(21,12,3)$ already attain all 225 classes. That particular choice of exponents is a separate arithmetic check.

These identities describe exactly what the helix can hide when the ellipse label is lost. They do not estimate how often primes in a long window sample any one of the grids.

[Where to look after the first reading](HelixAdaptive.md) treats equal starts and proves the sharp difference between two adaptive visits and four or five preselected visits.
