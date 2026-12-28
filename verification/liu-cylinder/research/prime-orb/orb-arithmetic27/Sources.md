# Sources and dependence of the Prime Orb argument

Page links use PDF page numbers. The Lean files under this folder contain the actual checked applications. The references below document the mathematical precedents and the scope of the comparison.

## HexagonMath

- Baiying Liu, [An alternative proof of the extended Riemann hypothesis for Dedekind zeta functions, v3, Lemma 10.5](https://hexagonmath.org/pdf/2612.01899v3#page=75). The characteristic-zero interpolation idea motivates the grouped coefficient identity in [OrbJet](OrbJet.lean). Here interpolation is performed at the exact finite values. We pay for the whole width box, pass to a graded face and charge a copy of the selected answer at one site. The estimates for the particular receiver are proved locally.
- Nick Scott, [Super Zeta, Prime-Cylinder Comparison, and the Extended Riemann Hypothesis, v1, §7.5](https://hexagonmath.org/pdf/2612.02047v1#page=38). The [upper comparison on PDF p. 39](https://hexagonmath.org/pdf/2612.02047v1#page=39) specifies the relation between depth, the Frobenius signal and the split auxiliary reduction. We retain the price and low readings and replace the terminal step. The concrete last-mask cylinders come from the subsequent local work below.
- Baiying Liu, [On a complete written proof of the Extended Riemann Hypothesis for Dedekind zeta functions, v1, PDF pp. 20–23](https://hexagonmath.org/pdf/2612.04369v1#page=20). The [example on p. 23](https://hexagonmath.org/pdf/2612.04369v1#page=23) separates injectivity on a large box from the role of a fixed digit prime. Our terminal argument avoids the former auxiliary reduction. A digit prime is still fixed at the outset.
- Adrian Diaconu, [Weil's Pairing, Arithmetic Tensors, and the Riemann Hypothesis for Quadratic Dirichlet L-Functions, v1, PDF p. 138](https://hexagonmath.org/pdf/2612.03769v1#page=138). The common-parameter interpolation step offers a comparison for tracking copies and nodes. Its quadratic application is outside the inputs to the Lean proof.
- Liu, alternative proof, [Theorem 20.1](https://hexagonmath.org/pdf/2612.01899v3#page=155), [Proposition 21.3](https://hexagonmath.org/pdf/2612.01899v3#page=174) and [§21.4](https://hexagonmath.org/pdf/2612.01899v3#page=175). The first estimates a normalized logarithmic index with exceptional components. The later steps treat an exceptional measure and averages. Our [window theorem](OrbRare.lean) and [point estimate](Points.md) count persistence of the specified prime weights and measure exception sets in the logarithm of the dilation. The parameters, objects and losses differ, so a comparison of the constants alone would be misleading.
- Liu, alternative proof, [Lemma 21.6](https://hexagonmath.org/pdf/2612.01899v3#page=177) and [Theorem 21.7](https://hexagonmath.org/pdf/2612.01899v3#page=178). The factorial identity and the truncated averaging argument are the starting point of [the written extension](Sharp.md). The theorem there concerns a smoothed discrepancy. We use the class of fundamental lifts to investigate sharp cuts and the role of a second period.

The first and second Liu papers and Scott's text were cross-checked against the project's [local verbatim index](../../output/liu/Verbatim/README.md). Examples include the commands below.

~~~powershell
& .\Liu-Lookup.ps1 alt 75 --limit 2500
& .\Liu-Lookup.ps1 erh 23 --limit 2400
& .\Liu-Lookup.ps1 scott 39 --limit 3200
& .\Liu-Lookup.ps1 alt 177 --limit 2100
~~~

## Local sources

The starting question is in Overseer Carl's report supplied by Nick. Its [Prime Orb library](../overseer-erh/tensor/orb-research/README.md) and [verification inventory](../overseer-erh/tensor/orb-research/Verification.md) describe what is known about the measurements. The following source preparations make the results available under unique module names.

| Module in this folder | Source and change |
|---|---|
| [OrbPrior](OrbPrior.lean) | Byte copy of [Bridge](../orb-access27/Bridge.lean) with the original partial-price criterion. |
| [OrbCyclic](OrbCyclic.lean) | Byte copy of [Cyclic](../overseer-erh/tensor/orb-research/motion/Cyclic.lean) with the common motion and the 139 sign calculation. |
| [OrbSigns](OrbSigns.lean) | Sign counting from [SignCount](../overseer-erh/tensor/orb-research/algebra/SignCount.lean), lines 386–545. The shared prefix is imported. |
| [OrbReturns](OrbReturns.lean) | Reassembled the nine [whole-cylinder](../whole-cylinder/) sources listed with their SHA-256 hashes in [returns.tsv](returns.tsv). |
| [OrbLastMask](OrbLastMask.lean) | Uses the final mask from [LastMask](../overseer-erh/tensor/orb-research/motion/LastMask.lean). The common cyclic development is imported once and the return module is renamed. |
| [OrbFoundation](OrbFoundation.lean) | Reuses the required price and digit portion of [RootedComparison](../../L37/native18/lib/RootedComparison.lean) and the initial price input from [RootedERH](../../L37/source437/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedERH.lean). The historical final comparison is excluded. |

The input hashes for these files are in [origins.tsv](evidence/origins.tsv). The [shared import manifest](evidence/upstream.tsv) identifies each source and compiled file used for the Lean replay. The workspace root is needed for links outside the package.

## What is still used

The work relies on the existing OpenAI mathematics and project implementations of tensor prices, the transfer and tag mechanism, low digits, resonance, number-field arithmetic and the historical analytic input. See the [price inputs](OrbFoundation.lean), [first windows](OrbScattered.lean), [signed test](OrbFixedSource.lean), [core recovery](OrbSignedCore.lean), [ordinary weight estimate](ArcOrdinary.lean) and the source attributions in the files. The pinned upstream revision referenced in the adapted sources is 0a7d702ba75db81ba09de7600adeefcd637588c1. The [Apache license](LICENSE) is included.

The local Lean Research Engine was consulted in addition to direct sources and earlier proof receipts. Its source matches, alternate representations and partial dependency graphs serve as search aids. The evidence used for dependencies here is the directed graph of actual compiled constants in the private replay. The graph follows terms and types through project declarations, stopping at the Lean and Mathlib environment. The scope of each check is given in [the verification guide](README.md).
