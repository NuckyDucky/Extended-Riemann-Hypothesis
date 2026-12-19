# Six visits, twenty axes

Fix the starting height at **12**. Take a count from the same unnamed ellipse at each visit. The goal is to identify the entire count function on a list of [independent prime axes](EllipseTower.lean). The axes can all lie beyond any prescribed cutoff.

**Six fixed visits can handle 20 axes. For 21 axes you need seven. If you choose the second location after seeing the first count, two visits suffice at either dimension.**

| Fixed visits $m$ | Largest number of axes at height 12 | First dimension requiring one more visit |
| ---: | ---: | ---: |
| 2 | 2 | 3 |
| 3 | 3 | 4 |
| 4 | 6 | 7 |
| 5 | 10 | 11 |
| 6 | 20 | 21 |
| 7 | 35 | 36 |
| 8 | 70 | 71 |
| 10 | 252 | 253 |

For $m\ge2$ the exact maximum is

$$
D_m=\binom{m}{\lfloor m/2\rfloor}.
$$

The same criterion works at every half-height with precisely one factor of 3 and one prime factor congruent to 2 modulo 3, counted with multiplicity. Factors congruent to 1 are unrestricted. The [gap theorem](HelixVisitCapacity.lean) exhibits actual prime lists of length $D_m+1$ for all $m\ge1$, with two adaptive visits and exactly $m+1$ fixed visits. This concerns how many readings we take. The size of the offsets and the cost of making the readings are separate questions.

## How to design the visits

At height 12 the half-height is $6=2\cdot3$. The [residue criterion](HelixFixedCost.md) permits at most one digit 0 and at most one digit 2 in the axis factors. All the other digits are 1.

Give each axis a different subset of exactly $\lfloor m/2\rfloor$ visits. Use phase 1 for that axis on visits in its subset, and phase 0 elsewhere. Suppose the factor on axis $i$ has digit 0 and the factor on $j$ has digit 2. Look for a visit in $S_i\setminus S_j$. It always exists because the two sets are distinct and have the same size. At this visit the shifted digits become 1 and 2. Every other digit stays nonzero.

With four visits the six possible axis labels are `12 13 14 23 24 34`. If the zero sits on `13` and the two sits on `12`, visit 3 works. Reversing the digits selects visit 2.

The [binary design](HelixMiddleLayer.lean) specifies residues of exponents. As in the [three-axis calculation](HelixAdaptive.md), choose whole turns within those phases to separate the different functions. The design can be fixed before seeing any counts.

## Why a third phase cannot fit another axis

A visit that misses digit 1 in one or more places can see only patterns that differ from 1 at all those places. Mark one of those axes for each such visit. Give every marked axis the set of visits assigned to it. These sets are nonempty and pairwise disjoint.

For an unmarked axis use only visits that received no mark, keeping the visits that miss digit 2 there. A pattern with a single zero at this axis forces at least one such visit. For two unmarked axes, put 0 at the first and 2 at the second. A successful visit must belong to the first set alone among those two. Switching the digits reverses that conclusion.

Thus every axis has a set of visits and no set contains another. This is an **antichain**. [Sperner’s theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/SetFamily/LYM.lean#L238) bounds its size by $D_m$. This upper bound on the number of axes continues to hold at every half-height having **at least** one factor of each required kind.

[Patterns](HelixThinPatterns.lean) · [Marking argument](HelixVisitSets.lean) · [Antichain bound](HelixSperner.lean)

## Where the older paint count returns

Take $d$ independent axes at height $4\cdot3^d$. Count the grids with negative residual sign. The [older color calculation](HelixColorPi.lean) gives exactly $\binom{2d}{d}$. Here the same integer is the maximum number of axes at height 12 using $2d$ fixed visits. At $d=3$ this compares 20 negative grids at height 108 with 20 axes resolved by six visits at height 12.

Applying the earlier [Stirling normalization](MemeStirling.lean) to that actual maximum gives

$$
\lim_{d\to\infty}\frac{1}{d(D_{2d}/4^d)^2}=\pi.
$$

The [maximum and limit proof](HelixCapacityPi.lean) allows a different prime cutoff at each $d$. The maximum is attained beyond each cutoff. The two counting experiments use different heights and different objects.

[Lean scope](../../../lean437/scopes/helix-capacity.json) · [Integer check](../prime-lists/helix_census.py)

[From a negative grid to a set of visits](HelixPaintBijection.md) gives the explicit bijection. In the 20-axis example, the literal zero and one exponents distinguish all 924 scalar functions.
