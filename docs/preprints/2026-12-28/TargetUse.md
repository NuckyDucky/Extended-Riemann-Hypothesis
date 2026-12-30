# Where the width condition returns

[All 530 targets](TargetUse.tsv) · [Checker](CheckRetained.py) · [Price proof](Energy.md) · [Original six paths](Width.md) · [Target list and run](EnergyReplay.json)

**The price pair no longer calls `Crossing.Term.width`. The matching theorem still does, in two places.** Both places keep the original internal widths while changing the four tables. Both copy the old proof of legality into the new column. This is a different use from bounding the number of summands or proving the energy drop.

## One extra dependency, two paths

The [matching theorem](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMatching.lean#L78) starts with integer tests and finds errors in distinct rows and columns. Its statement already reaches 13 Tensor names, including the crossing record, the four table projections, the readout and the size predicate. Its proof reaches 14. The sole additional Tensor name is `Term.width`.

Follow `Rows.matching → Rows.many → Rows.survive`. The [rectangle argument](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRowCover.lean#L54) needs both of the following operations.

1. [`Digits.piece`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDigits.lean#L68) extracts one signed bit on each face. It preserves $u,v$ and the proof of $u+v\le w$ and resets the exponent tag to zero.
2. [`Tile.rectangle`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTile.lean) reaches [`Tile.restrict`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTile.lean#L67). This changes the external labels, zeros the entries outside a chosen tile and keeps the same proof and exponent tag.

If either definition is supplied with only its type dependencies, the other route still reaches the projection. Supplying both cuts this reference in the graph. The [HIGH priority record](EnginePriority.json) now tracks this consumer separately under `orb-width`, part `rows`, at event 62. Its original graph still describes the earlier price pair. This calculation leaves both operations to be supplied. It gives no reason to omit the legal width condition from either operation.

[The price proof](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L344) has a different job. It constructs the integer tests and applies them against a purchase. It can use [the constructor](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L75) to obtain the inequality. The matching theorem is a separate consequence of having the tests.

## All uses in this replay

I checked the union of the 530 selected targets, covering 44,070 project declarations. Exactly **seven** reached declarations refer directly to the old projection. All seven references occur outside their users' types. The last column counts targets reaching the indicated caller. A target can appear on several rows.

| Direct user of `Term.width` | How it uses the inequality | Targets |
|---|---|---:|
| [`AxisTables.column_bound`](Width.md) | Limits the number of summands | 104 |
| [`AxisTables.scale`](Width.md) | Carries the certificate into a rescaled term | 96 |
| [`Spot.aux_card`](Width.md) | Bounds auxiliary choices | 95 |
| [`Spot.child`](Width.md) | Controls load and energy | 95 |
| [`Digits.piece`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDigits.lean#L68) | Carries the certificate through binary expansion | 16 |
| [`Product.product._proof_2`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbProduct.lean#L62) | Adds two legal width budgets when multiplying terms | 12 |
| [`Tile.restrict`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTile.lean#L67) | Carries the certificate through restriction | 7 |

The first four are the callers in [the original price comparison](Width.md). The three others appear when we look beyond that pair. Among the 530 targets, **124** reach the projection. Six already reach it from their statements. Another 118 reach it only through additional dependencies. All 42 targets added in the width and energy supplements avoid that name. In nine of the earlier targets, including matching, this is the only Tensor name beyond the statement. The projection's absence says nothing by itself about whether the inequality is used.

## Separate the statement from the proof

For each target the [table](TargetUse.tsv) gives two sets of counts. The first counts reachable project declarations, including the root. It also counts the subsets whose defining modules begin with `OAI.` and `OAI.NumberTheory.Transcendence.Tensor.`. The second partitions the Tensor names.

* **From the statement** starts with the constants in the target's Lean type, then follows all references of those constants. For example, using a predicate can bring in the body of its definition. Only the first step is limited to the type.
* **Additional** counts the remaining Tensor names reached from the complete theorem. A name reached both ways is counted once, under the statement.

| Proof | From statement | Additional | Total Tensor |
|---|---:|---:|---:|
| [Single exact column, both rank bounds](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawRank29.lean#L71) | 0 | 0 | 0 |
| [Sharp uniform table bound](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L48) | 1 | 0 | 1 |
| [Matching of errors](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMatching.lean#L78) | 13 | 1 | 14 |
| [Reject a purchase given separation](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L82) | 70 | 36 | 106 |
| [Fixed-width receiver estimate](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbEndpoint.lean) | 27 | 97 | 124 |
| [Construct separation by energy](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L332) | 11 | 4,314 | 4,325 |
| [Compatible prices by energy](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L344) | 25 | 5,090 | 5,115 |

The uniform table estimate uses only `Crossing.Label` from Tensor. It quantifies over arbitrary tables. The matching theorem asks about *legal* columns, so it carries the definition of the crossing term. Most of the final price dependencies arise in the construction that supplies the tests and prices.

Each target falls in one column of the following table. The third numeric column requires at least one Tensor name and no additional ones. Each cell counts targets.

| Added in | No OAI owner reached | Other OAI owners only | Tensor covered by statement | Further Tensor names | Total |
|---|---:|---:|---:|---:|---:|
| Baseline | 114 | 80 | 16 | 68 | 278 |
| Comparison | 36 | 3 | 46 | 125 | 210 |
| Width | 0 | 0 | 4 | 3 | 7 |
| Energy | 12 | 0 | 11 | 12 | 35 |
| **Total** | **162** | **83** | **77** | **208** | **530** |

All rows use the same 29 upstream stopping points as [the joint replay](Replay.md). A local module can adapt an argument from an upstream source. Owner counts do not establish intellectual origin or independence of the mathematics. The targets overlap and were selected for different jobs. In particular, adding several small lemmas to the list changes the percentages without changing the price proof.

## Reproduce the split

Run these from this directory in a complete checkout. The second command prints all 14 Tensor names for the matching theorem, the two paths and the role of each name. The last command shows the single label type in the table estimate.

```sh
python3 -I -B CheckRetained.py
python3 -I -B CheckRetained.py --target PrimeOrb.Rows.matching
python3 -I -B CheckRetained.py --target FieldTarget.AxisTables.binary_capacity_iff
```
