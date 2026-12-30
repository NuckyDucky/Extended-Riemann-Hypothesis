# What the price proof still uses

[Counts by module](Retained.tsv) · [All 530 targets](TargetUse.md) · [Check the sets](CheckRetained.py) · [Original theorem ranking](../../../verification/liu-cylinder/research/prime-orb/Ranking.md) · [Why 112 names left](Exit.md) · [Final energy estimate](Energy.md)

**The largest surviving part of the proof is the search for a missing patch.** The [slot argument](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L135) reaches 3,849 Tensor names. At a common scale, two compressions approximate a host $F_0$ by $A$ and then $A$ by $B$, each within $1/4$ modulo two. If every slot supplied a patch, $F_0(x)-B(x)$ would lie within $1/2$ of an even integer for every $x$. The host gives an $x$ where this difference equals one. This forces an interval of failed patches. The [descent](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L234) then converts those failures into integer tests. Page 5 of [the paper](PrimeOrb.pdf) gives the mathematical argument.

## Assign each name once

Each column counts Tensor declarations reached from a proof of the same pricing statement. I assigned a shared name to the first applicable row in the order shown. For example, the direct descent reaches 600 names, 101 of which the slot argument already uses. The descent adds 499.

| First use | Direct | Explicit width | Energy |
|---|---:|---:|---:|
| [Find a missing slot](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L55) | 3,849 | 3,849 | 3,849 |
| [Turn failure into integer tests](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L285) | 499 | 490 | 476 |
| [Use the tests against a single purchase](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L82) | 75 | 75 | 75 |
| [Deduce failure of full order from the rejected purchase](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L342) | 13 | 13 | 13 |
| [Recover compatible prices](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFourSupply.lean#L54) | 702 | 702 | 702 |
| **Total** | **5,138** | **5,129** | **5,115** |

The exact sets in the first, third, fourth and fifth rows agree across all three proofs. Every change in Tensor membership occurs in the descent row. The single-purchase argument alone reaches 106 names. Of these, 31 have already been counted. The 13 additional names needed at order failure all come from the `Layout` namespace. The passage to prices includes the non-tree witness, the product formula and reduction at the digit prime. The numbers measure reachability. Changing the order in which shared names are assigned can change the row totals.

Across the complete project, the original pair uses 8,455 declarations and the energy pair uses 8,575. The new route drops 167 project names and adds 287. Of the original 5,250 Tensor declarations, it retains **5,113**. The two additional Tensor declarations are the constructor eliminators. They account for the difference between 5,113 retained and 5,115 reached. The total number of declarations in the project proof increased even as the mathematical induction became shorter.

[The first 112](Exit.md) and [the 27 later changes](LaterExits.tsv) account for all 137 original Tensor departures and the two additions. Each later row gives the name, owner, users in the indicated proof, original tier where applicable, and the step that took over the work. The listed suppliers can have different signatures. Every recorded incoming edge to these 27 changed names lies outside its user’s type.

| Original classification | Originally reached | No longer reached | Retained |
|---|---:|---:|---:|
| Epics | 178 | 0 | 178 |
| Novels | 533 | 1 | 532 |
| Chapters | 1,067 | 33 | 1,034 |
| Poems | 1,777 | 83 | 1,694 |
| All ranked theorems | 3,555 | 117 | **3,438** |
| Other declarations | 1,695 | 20 | 1,675 |

The [owner table](Retained.tsv) has one row per defining module across the four price sets. Its first four counts are whole-proof membership, followed by original-to-energy losses and additions. The next five columns partition the energy proof as above. The tier columns count retained theorems using the [existing ranks](../../../verification/liu-cylinder/research/prime-orb/Ranking.tsv). `other_retained` contains the retained original declarations outside that ranking. New names have no original rank. The last two columns split the slot argument.

## Which dependencies would come back through the receiver?

Comparing against the original supplier sets gives an independent check of the final total. The energy proof retains 4,323 names from the matrix side and 821 from the local product. It retains 31 names common to both. Counting the two new constructor eliminators gives $4{,}323+821-31+2=5{,}115$.

The [checked receiver](Exit.md) still calls the original price proof and reaches **5,254** Tensor declarations. If I stop at that proof and retain the dependencies of its statement, the receiver reaches 359. Each of the four price proofs in the owner table already reaches the same 355 of these. **None of the 137 departures returns through this part of the receiver.** The other four names are the same in each comparison.

| Pair combined with the 359 remaining names | Union |
|---|---:|
| Original | 5,254 |
| Direct | 5,142 |
| Explicit width | 5,133 |
| Energy | 5,119 |

I checked these set unions for `ByChain.receiver` and the two consumers listed in [the first audit](Exit.md). Only the original row describes the receiver as compiled. The other three rows show what overlaps with each alternative price proof.

## Where the epics are

The slot step contains 140 of the original 178 epics. Its [eight assembly results](Obstruction.md) together reach 1,866 Tensor names, leaving **1,983 across 45 modules**, including **55 epics**, outside those sets. This count uses the joined environment. In the earlier loaded environment the corresponding figures were 1,880 and 1,984. In particular, the joined proof attributes `Graded.Numeric.assemblyStep` to `OrbNumeric`. These eight assembly results are a different list from the eight [installed replacements](Replay.md).

The largest groups outside the eight belong to `GrammarReplace` (171), `GrammarExpand` (158) and `GrammarReset` (116). A concrete path runs from `Slots.windows` through `Slots.contradiction`, [`Flex.Path.compress`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L235) and [`Flex.Path.advance`](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L164). The count of configurations reaches `Knit.Cfg.ext`, ranked 10. The output proof reaches `Knit.existsUnique_valid`, ranked 11. Both lie outside the eight assembly sets.

## Why supplying the eight does less than their size suggests

I simulated keeping each of the eight statements and its type dependencies while withholding its proof. This leaves the eight statements as mathematical obligations.

| Reachable in the slot argument | Tensor names |
|---|---:|
| Outside the eight sets | 1,983 |
| Still reached by other paths inside the sets, excluding the inputs themselves | 592 |
| Supplied names with Tensor owners | 7 |
| Additional names restored by keeping the types | 25 |
| **Remaining** | **2,607** |

Thus 1,242 names disappear from the slot proof. Only **1,241** disappear from the entire price proof. The energy pair would still reach 3,874 names under this simulation. The exact difference is [`Map.area_cons_closed`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskBasic.lean#L55). If a vector $x$ closes the list $a$, then $x+\sum a=0$ and their wedge product vanishes. Adding $x$ at the front leaves the signed area unchanged.

- The search uses that identity through [disk routing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean#L266) inside the assembly proofs.
- The descent reaches it again through exact expansion, decoding and [area substitution in the network](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchNetwork.lean#L184). That path survives all eight simulated stops.

There is a useful normalization check against the cylinder work. The [disk wedge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Disk.lean#L39) is the determinant on rational vectors. Our [planimeter edge](../../../verification/cylinder-painting-research/CylinderPlanimeter.lean#L11) is half that determinant on real points. The [commutator entry](../../../verification/liu-cylinder/research/prime-orb/orb-reinforce28/OrbPlanimeter.lean#L23) is four times the edge. Comparing the displayed definitions after casting the coordinates gives the factors of two. The list of vectors and the sequence of vertices have different closing conventions. This comparison supplies no replacement for the disk proof.

## Inspect a specific dependency

Run these from the directory containing this note. The checker reconstructs the project graph and verifies all owner totals. It accepts a full name or a name relative to `OAI.NumberTheory.Transcendence.Tensor.Diagonal`. The traces follow shortest paths in each proof and identify type references. They also show what would survive in the slot argument and in the last price proof if we supplied the eight assembly statements. A different path may also exist.

```sh
python3 -I -B CheckRetained.py
python3 -I -B CheckRetained.py --trace Crossing.Term.width
python3 -I -B CheckRetained.py --trace Map.area_cons_closed
python3 -I -B CheckRetained.py --trace Knit.existsUnique_valid
python3 -I -B CheckRetained.py --outside
```

In the area example the path through routing disappears. The remaining path contains `Approx.exact_expansion`, `Decoder.finish` and `Network.Joint.area_subst`. The last command writes the 1,983 names, their owners and any original ranks as a tab-separated table on standard output. Diagnostics go to standard error. [The energy receipt](EnergyReplay.json) and [its checker](CheckEnergy.py) cover the public proof. This analysis makes no claim that a particular owner or reference is logically indispensable.
