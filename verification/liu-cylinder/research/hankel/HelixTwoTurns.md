# Exactly two complete turns

At height $A+2B=12$ take six independent prime axes, four fixed visits and a single ellipse, unknown but fixed throughout. The aim is to recover its whole count function on the six axes. There are **112 distinct functions**. The [binary decoder](HelixBinary.md) for five or more visits does not apply at this smaller size.

Label the axes $12,13,14,23,24,34$. Here is a plan that works. Entry $e_i$ means multiply the starting integer by the $i$-th prime to that power. Each visit starts afresh.

| Visit | 12 | 13 | 14 | 23 | 24 | 34 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | **4** | 1 | 1 | 0 | 0 | 0 |
| 2 | 1 | 0 | 0 | 1 | 1 | **3** |
| 3 | 0 | 1 | 0 | 1 | 0 | 1 |
| 4 | 0 | 0 | 1 | 0 | 1 | 1 |

The cost of a plan is the sum of $\lfloor e_i/3\rfloor$ over the 24 entries. The two bold cells add exactly two complete turns. They preserve all the colors modulo three. The counts retain the extra height.

## Why a turn is needed twice

For each axis $i$ there are [two possible starts](HelixLonePair.lean) whose counts at a visit differ by a quantity determined by a single integer
$$
D_i(e)=e_i\prod_{j\ne i}(1+e_j).
$$
This counts the divisors of the visit multiplier containing that prime. Three times the difference equals $2D_i-8\chi(D_i)$, where $\chi$ has values $0,1,-1$ at residues $0,1,2$ modulo three. Thus the readings [coincide exactly](HelixFourHits.lean) when $D_i=0$ or $4$.

For any successful plan of this size, [reduction modulo three](HelixSixShape.lean) gives three ones and three zeros on every row. A row with no complete turns gives every axis either zero or four choices, so it cannot distinguish this pair for any axis.

Suppose just one cell has a full turn. On its row choose an axis outside the three ones and different from that cell's column. This axis still has exponent zero. All other visits have no turns. The corresponding pair remains invisible. The [lower bound](HelixTwoTurnsLower.lean) works even if a single cell carries several full turns.

## Why two suffice

[Count codes](HelixCountCodes.lean) list the possible factors and coefficients, identifying pairs that give the same function. The [reduction to codes](HelixCodeSeparation.lean) shows why it suffices to distinguish these rows. In [HelixTwoTurns.lean](HelixTwoTurns.lean) kernel reduction checks the 112 codes, checks distinctness of all four-count outputs and computes the cost. The theorem `two_turns_minimum` combines this with the lower bound for arbitrary independent prime axes.

As a separate check, [the census](../prime-lists/helix_census.py) holds the displayed binary pattern fixed and adds complete turns in all possible ways, allowing repetition. With zero, one and two added turns, the best numbers of distinct outputs are 100, 108 and 112. Exactly 60 of the 300 two-turn placements work on these labeled rows. The finite check concerns this pattern. The Lean lower bound ranges over every four-visit plan.

[Lean 4.37 scope](../../../lean437/scopes/helix-two-turns.json)
