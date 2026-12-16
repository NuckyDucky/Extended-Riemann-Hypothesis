# The middle quaternion and fresh readings

The page numbers below refer to Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, version 2. They identify the comparison. These proofs use project sources and Mathlib.

## What inserting a corner measures

Write T and R for the existing turn and reverse turn in [CylinderCornerInteraction](../../cylinder-painting-research/CylinderCornerInteraction.lean). The product in either order is 36. [LiuBetween](LiuBetween.lean) proves that TqR = RqT precisely when the imaginary coordinates of the integral quaternion q are (a, a, −a). All the combined interaction marks satisfy this condition. The three original corners give the following table.

| q | TqR | RqT |
| --- | --- | --- |
| A = i − j | 36C | 36B |
| B = j + k | 36A | 36C |
| C = −i − k | 36B | 36A |

For the ordered pairs (−2, 2), (0, 0), (2, −2), the direct i-coordinate is −12, 0, 12. The k-coordinate with A inserted is 144, 0, −144. The factor −12 is exact. Both readings require the signed contributions. Neither supplies an extra prime measurement.

## The finite tests on pp. 127–144

[LiuAllocation](LiuAllocation.lean) enumerates 3,888 vectors. Each column separately keeps nine. The intersection keeps three. The two columns already have nonzero determinant. [LiuThirty](LiuThirty.lean) places the old slots 8 and 9 at slots 10 and 11, counting from one. The larger test has 13 surviving prefixes at length 16, including all three old pairs. At length 17 one prefix survives and the pair is (0, 0). Length 20 still has one prefix. Passing a prefix test does not assert existence of a completion.

Run `python3 liu_thirty.py` here to reconstruct the 30 rows by rational interval arithmetic and compare them with the Lean input. The ordinates, radii, residual intervals and tail allowances are supplied inputs. The finite tests do not prove that the analytic quantities lie in those intervals.

## What the other readings recover

- [LiuCylinderReturn](LiuCylinderReturn.lean) proves fixed-coset membership is unchanged between g and its square after the same power and conjugation whenever g⁵ = 1 (pp. 100–104). Its modulo-five Möbius identity inverts coefficients of the form χ(k)b. Using the two slots as labels does not identify the groups A₅ and S₃.
- For the degree-24 reading P and the sextic reading s, set A = P − s and H = P − 4s (pp. 177–180). Then 3P = 4A − H and 3s = A − H. The even terms of H vanish when r² = 1. These are coefficient identities. A global field quotient requires the corresponding field and Artin identifications.
- [LiuFreshReadings](LiuFreshReadings.lean) distinguishes the two lists that agree under the old sheet reading. [LiuOriginalProbe](LiuOriginalProbe.lean) identifies the mixed coefficient with a finite sum of products and exactly recovers the original discrepancy on the same prime set. Its `ProbeTest` is equivalent to both `LiuPrime.Test` and `PairTest` with the original mesh quantifiers. These equivalences leave the estimate as a hypothesis.
- [LiuDeficit](LiuDeficit.lean) proves the normalized integer constraints on p. 173, sum −1 and squared sum 1, characterize one missing coordinate. A mixed reading using the resulting mask extracts the corresponding entry of any real list.
- `python3 liu_moment_budget.py` checks two rational upper bounds for the proposed interpolation remainders on pp. 145–154. It checks the numerical inequalities separately from interpolation, sampling and rounding.

## Two different marking rules

[HigherCircles](HigherCircles.lean) constructs higher fixed circles and independent incoming whole turns. [DottieWinding](DottieWinding.lean) recovers the signed incoming sheets from a single marked step. [DottieDecoder](DottieDecoder.lean) reconstructs the input given the common first landing, parameter, delay and terminal reading, under the stated noncommutation hypotheses. At π/2 two different sign words can collide. [DottieTriplets](DottieTriplets.lean) separates all triples by a mixed initial mark and exhibits four-step collisions for every initial tangent.

[DottieFresh](DottieFresh.lean) adds a mark at every step. Its `run_injective` uses Mathlib's transcendence of π to distinguish finite sign and winding histories at π/2 with exact readings. [DottieTimed](DottieTimed.lean) handles equal lengths on the planar Dottie fixed pair using the stated weight. [DottieOriginal](DottieOriginal.lean) connects the rotor to the original triplet frame and recovers unknown length using a second, calibrated reading. None of these injectivity statements provides an error tolerance for approximate observations.

See the [Lean 4.37 runner](../../lean437/README.md). The two groups are `middle` and `dottie`.
