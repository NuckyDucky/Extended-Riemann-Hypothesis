# Why two fixed visits never win

Take the same unnamed ellipse at each visit. You know its starting height $A+2B=2N>0$. How many readings, chosen in advance, determine the entire count function along three independent prime axes?

**Factor $N$ and count just two things.** Let $k$ count factors equal to 3, and let $s$ count prime factors congruent to 2 modulo 3. Count repetitions. The entries below are exact minima.

| $k$ down, $s$ across | 0 | 1 | 2 | 3 or more |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 1 |
| 1 | 1 | 3 | 3 | 4 |
| 2 | 1 | 3 | 5 | 5 |
| 3 or more | 1 | 4 | 5 | 5 |

For example, $N=6$ needs three fixed visits. Moving to $N=12$ still costs three. One more factor of 2 takes $N$ to 24 and raises the cost to four. Starting instead at $N=12$ and multiplying by 3 takes $N$ to 36 and raises the cost to five. All four heights need just two visits when the second choice can [depend on the first count](HelixForward.md).

The [fixed minimum theorem](HelixFixedCost.lean) applies to every list of three axes satisfying [independence](EllipseTower.lean). It counts possible **functions**. Different starts or labels can give the very same function. The result also says that if a particular pair of locations succeeds, there exists a single location that succeeds. The single location can be somewhere else.

## Which patterns can occur?

For a start $n$ and axes $p_i$ write $x_i=1+v_{p_i}(n)$. The [height condition](HelixCover.lean) is $\prod_i x_i\mid N$. Reduce each $x_i$ modulo 3. In **any** number of independent axes, a pattern is possible exactly when it has at most $k$ zeros and at most $s$ twos.

A zero uses a factor 3. A product that is 2 modulo 3 has at least one prime factor that is 2 modulo 3. This accounts for the necessary supplies. Conversely, put a 3 at each zero, one available prime of residue 2 at each two, and a 1 elsewhere. Their product divides $N$. [Prime counts](HelixPrimeSupply.lean) · [Both directions](HelixFeasible.lean)

## What a visit can see

A visit $e$ misses digit $-e_i\bmod 3$ on axis $i$. It can read the signed part precisely when none of those missed digits occurs in its corresponding position. The [covering theorem](HelixCover.lean) lets us add whole turns to the chosen phases so that the readings separate all functions. The three digits in a phase specify remainders of offsets. The smallest offsets with these remainders may still give ties.

The designs use the following phase lists. [Reflection](HelixPhaseReflection.lean) interchanges $k$ and $s$ by switching 0 with 1 in each phase and leaving 2 alone.

| Available digits | Phases before adding whole turns |
| --- | --- |
| $k=0$ | `000` |
| $k=1,\ 1\le s\le2$ | `100 010 001` |
| $k=1,\ s\ge3$ | `000 100 010 001` |
| $k,s\ge2$ | `000 011 101 110 222` |

The [two-visit obstruction](HelixNoPair.lean) already occurs at $k=s=1$. Suppose the missed digits are $e_i$ and $f_i$. If any $e_i\ne f_j$ with $i\ne j$, put those two digits at $i,j$ and a 1 in the third position. The pattern is affordable and both visits miss it. Otherwise all six missed digits agree. Putting that common digit at a single position suffices.

For the higher minima, fix the first digit and count the visits reaching that slice. Each visit reaches exactly two slices. Two rectangles of size $2\times2$ always leave a point uncovered in a $3\times3$ slice with one corner removed.

* At $(k,s)=(1,3)$ two slices require three contributions each. The other needs at least one. Seven contributions require four visits.
* At $(2,2)$ the cube lacks just `000` and `222`. Every slice requires three contributions. Nine contributions require five visits.

Adding more factors preserves these lower bounds. The [matching designs and bounds](HelixCoverExtremes.lean) complete the table.

[Three-axis reduction](HelixDigitCube.lean) · [Lean scope](../../../lean437/scopes/helix-fixed-cost.json) · [Independent enumeration](../prime-lists/helix_census.py)

The enumeration generates patterns from actual ordered divisors for $1\le N\le1000$ on three axes and for $1\le N\le120$ on one through five axes. It searches the 27 possible phases directly for each of the sixteen table cells. The general result follows from the Lean proofs.

[Six visits, twenty axes](HelixCapacity.md) holds the height at 12 and varies the number of axes. It gives the exact fixed capacity and arbitrarily large gaps from the two adaptive visits.
