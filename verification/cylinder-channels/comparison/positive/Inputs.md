# One turn detects an upper-field zero

[FocusedCylinder](source/FocusedCylinder.lean) proves the same all-field statement as [GuardedCylinder](source/GuardedCylinder.lean). To see where the two proofs differ, start at the contradiction. An off-line zero on the right would force every dilation of a band to fail the signed determinant test at arbitrarily late scales. The comparison gives a passing dilation at every sufficiently late scale. These statements conflict at the first forced scale beyond the comparison cutoff.

## How much of the cylinder must we read?

Let $U$ be the degree-24 field and $B$ its degree-eight commutator field. Normalize the meromorphic order by $a_K(z)=\mathrm{ord}_z(\zeta_K)/[K:\mathbb Q]$. The subgroup fixing $B$ consists of $1,g,g^{-1}$. The degree-one prime series summed over this subgroup has residue $-a_B(z)$. The identity contributes $-a_U(z)$. Subtract and use equality of the two inverse-turn weights. [OrbitAnalyticTurn.turn](../source/OrbitAnalyticTurn.lean) gives the following residue for **either** turn.

$$
r_g(z)=\frac{a_U(z)-a_B(z)}{2}.
$$

At $1$ the pole orders are both $-1$, so $r_g(1)=(-1/24+1/8)/2=1/24$. In the right half of the critical strip the lower-field argument gives $a_B(z)=0$. A zero of order $m>0$ upstairs then gives $r_g(z)=m/48$. In particular the residue of a simple zero would be $1/48$. This computes exactly how much of the signal survives the projection.

In `FocusedCylinder.checks` we fix $g$ first. The selector runs on a one-element index set. The sign condition on the real interval follows from nonnegative orders. Any upper-field zero now forces the same inverse direction to have excess on every dilation of some band, beyond every starting cutoff. `CylinderERH.reverse` turns the passing determinant into a contradiction. This proves the order condition both for the two-moment disks and for the remaining region. The argument uses equality of inverse weights in this layer. The subsequent arbitrary field lifts retain the general relative selector.

## What the comparison actually consumes

| Required conclusion | Input used here | Why it suffices |
|---|---|---|
| A Frobenius series for each direction in a Galois field | [OrbitReciprocity](../source/OrbitReciprocity.lean) | Each cyclic Galois character is sent to a matching Hecke character. The character expansion only uses this direction. The two norm bounds, cyclotomic tests and Hecke theory remain inputs. |
| A product formula for a chosen embedding | [OrbitIntegerPrice](../source/OrbitIntegerPrice.lean) | The relay supplies integer coefficients via `R.int`. The tensor upper bound on these coefficients is unchanged on restricting the price to $\mathbb Q$. The archimedean height condition remains over the number field, for the **same** price. |
| A passing dilation | [OrbitFocused.from_inputs](../source/OrbitFocused.lean) | The product formula and the prime estimate give a ceiling. [OrbitGuard.crosses](../source/OrbitGuard.lean) supplies a block strictly above it. Excess on every dilation would bound that block by the ceiling. |
| The signed matrix bound | `OrbitFocused.matrices` and `OrbitFocused.cylinder` | The exact determinant test transfers the passing dilation. The degree-24 case uses the twelve-class decoder and the Super Zeta observations. |

The integer condition ranges over every finite layout and integer coefficient array. `OrbitFocused.input` obtains it from OpenAI's stronger bound via `Price.Height.heightObstruction`. A new direct construction of the same price satisfying `OrbitIntegerPrice.LocalInput` could replace that step without changing `from_inputs`. The tensor obstruction and Hecke results are still used by the proof here. [OpenAI math at the pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) supplies the upstream arguments adapted in the linked modules, under the [Apache 2.0 license](../UPSTREAM-LICENSE).
