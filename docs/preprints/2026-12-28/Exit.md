# Why 112 Tensor declarations leave the price proof

[Individual interviews](ExitInterviews.md) · [All 112 rows and direct users](Exits.tsv) · [Joined replay](Replay.md) · [Four-site obstruction](Obstruction.md)

**All 112 departures occur on the obstruction side of the price proof.** The coordinate swap simplifies how I use a test, but the full proof still uses the one Tensor name saved by that simplification. I checked where each name first disappears and where its job goes.

## Four proofs of the same statement

I followed types and proof terms and counted names by defining module. The original row is the earlier Prime Orb price pair with the same eight replacements as the other three rows.

| Price pair | All project names | Tensor names | Tensor modules | Original Tensor names missing | New Tensor names |
|---|---:|---:|---:|---:|---:|
| [Original](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbInput.lean#L27) | 8,455 | 5,250 | 94 | 0 | 0 |
| [Schedule](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbClose.lean#L24) | 8,479 | 5,200 | 93 | 54 | 4 |
| [Integer](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbReturn.lean#L54) | 8,499 | 5,179 | 93 | 72 | 1 |
| [Direct](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L111) | 8,549 | 5,138 | 93 | 112 | 0 |

Across the whole project, 132 names leave and 226 enter. The total **increases by 94**. Twenty departures are outside Tensor, with 13 in `RootedPrice`, five in `OrbFoundation` and two in `OrbInput`. Among the additions, 22 use the Tensor namespace but belong to `OrbWide`. Conversely, 1,161 names in the final Tensor set have spellings outside that namespace. Counting declaration prefixes gives a different answer.

### How the exits rank

Of these 112 names, 92 are theorems on the [original ranking](../../../verification/liu-cylinder/research/prime-orb/Ranking.md). The other 20 are outside that theorem inventory. I kept the original tiers so the comparison measures which names left, independently of how a new ranking might score them.

| First absent | Poem | Chapter | Novel | Epic | Other declarations | Total |
|---|---:|---:|---:|---:|---:|---:|
| Schedule | 36 | 10 | 0 | 0 | 8 | 54 |
| Integer | 11 | 4 | 0 | 0 | 3 | 18 |
| Direct | 17 | 13 | 1 | 0 | 9 | 40 |
| **Total** | **64** | **27** | **1** | **0** | **20** | **112** |

The only novel to leave is `Bus.Small.tile_len`, rank 710. It bounded the bit length of a tile identifier by $B(200)$. The [new row count](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L49) pays for length at most $\lfloor B(1000)/4\rfloor$. **All 178 epics remain.** The [offline map](WidthMap.html) lets you select a tier, inspect a particular exit and follow its earlier users. The [surviving dependencies](Retained.md) explain where the epics enter the proof.

### The same 112 on both sides

Let $L$ be the Tensor names used by the earlier local-product proof. Each price pair reaches exactly the union of $L$ with the corresponding construction below. I compared the sets, including the **same 32 names** in every intersection.

| Pair | Construction | Names reached | $L$ | Shared | Union |
|---|---|---:|---:|---:|---:|
| Original | `OrbMatrixInput.matrix_obstruction` | 4,460 | 822 | 32 | 5,250 |
| Schedule | `Schedule.obstruction` | 4,410 | 822 | 32 | 5,200 |
| Integer | `Integer.separation` | 4,389 | 822 | 32 | 5,179 |
| Direct | `Direct.separation` | 4,348 | 822 | 32 | 5,138 |

The direct proof never invokes the earlier `OrbPriceInput.local_product` or `matrix_obstruction`. Its two actual branches are [failure of the four-site order](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L107) and [the price pair from a supplied witness](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFourSupply.lean#L54). They use $4{,}436+805-103=5{,}138$ names. The construction of prices from pairs, passage to the global product formula and digit reduction survive.

The table ends with the direct proof. In the subsequent [width rewrite](Width.md), `Term.width` is the first of the 822 local-product names to leave. The replacement retrieves the same inequality from the constructor. The [energy proof](Energy.md) then uses it to obtain a stronger decrease at each crossing.

## What changed at each step

### 1. Two scheduled compressions replace a general promise

**54 originals leave.** The [original proof](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbFoundation.lean#L190) first obtained a general compression theorem. It used that theorem twice, each time with a threshold. It then chose one scale meeting both thresholds. [The scheduled argument](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L46) arranges two runs at the same prescribed large scale. Each run asks for patches at the widths it uses.

The decisive order stays $F\to A\to B\to x$. The host selects the last input $x$ after seeing $B$. Both quarter-error estimates modulo two hold for **every** input. They still apply at that last choice. The original Prime Orb proof already assembled this last contradiction itself. It never called `NoCrossing.assemblyStep` to do so.

The 54 include 38 names from `GrammarStep` and 16 from seven other modules. Four temporary names appear, giving a net reduction of 50. Three concern the intermediate `NoCrossing` record. The fourth, `Grammar.Params.width.eq_1`, supports the fixed schedule.

### 2. A failed expansion supplies a test at a particular width

**18 more originals leave.** Seventeen belong to the crossing, patch and straightening steps. The other one is `Recut.Starter.slabs`. The [new descent](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L125) fixes $K,L,H$, sets $M=12000K+3$ and $J=(4K)^2+1$, and supplies constants $c,d$ with $d>0$. For every sufficiently large $w$, failure of the prescribed expansion implies a test at $\lfloor w/J\rfloor$. The induction combines the parent and child budgets by maxima and keeps the test width fixed.

This proof still uses approximation of a crossing, exact expansion, the two boundary corrections and masking. The [recut input](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTight.lean#L29) moves from $B(10000)$ to $B(1002)$, eventually to [$B(1000)+10$](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L31). The output parameter remains 10000. The three temporary `NoCrossing` names also disappear, so the step removes 21.

### 3. Flexible widths and a different first output

**40 more originals leave.** These are 15 from `GrammarStep`, 19 from `PhaseALoomHost` and six from `PhaseA`. The temporary width equation also leaves, giving 41. That equation for the old fixed schedule and the field `Crossing.Term.width` are different declarations.

* [The flexible schedule](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L56) takes $0<R\le T$ and $4096 W_r\le W_{r+1}$ for $r<R$. The patch calls use $W_0,\ldots,W_{R-1}$, with expansion at twice the selected width. The last width $W_R$ must fit the output budget but needs no patch. The initial stock pays for the chosen round count. The original one-step approximation and charge bounds remain.
* [The first output](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L204) now uses parameter 900 in place of 100. The [row certificate](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L28) permits $2^{\lfloor B(1000)/4\rfloor}$ records in place of $2^{B(200)}$. Two tile identifiers and two port bits per identifier still fit. The old charge, slope and limit constraints survive. Several entries have a new name because the proof now reads an unchanged bound from a different record.

Together $54+18+40=112$. There are 92 theorem-valued declarations and 20 others. Those 92 include 29 numbered proofs generated by Lean. The [individual accounts](ExitInterviews.md) attach these helpers to 13 parent declarations. Only the module `Diagonal.Final` disappears completely. Its four reached names were `PhaseA`, `PhaseA._proof_1`, `CompressionImpliesPhaseA` and `CompressionImpliesPhaseB`. The other twelve affected modules still contribute to the proof.

## What the swap saves

The final 41 are already gone when I compare the two proofs of `CylinderTest.Separation`. I checked that conclusion a second way. For each price proof I stopped the walk at separation, followed all references in its type, and compared the remaining Tensor set. In the integer route 822 names remain. In the direct route 821 remain. The difference is exactly [`Crossing.Term.width`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L43). The old and new purchase lemmas also differ by precisely this one Tensor name, 107 versus 106, under their respective hypotheses.

Both proofs supplying separation already reach that name. To isolate the effect I formed all four unions of the stopped walks with the two supplier sets.

| Proof supplying separation | Integer consumer | Direct consumer |
|---|---:|---:|
| Integer, 4,389 names | **5,179** | 5,179 |
| Direct, 4,348 names | 5,138 | **5,138** |

The diagonal entries are the two full checked proofs. The other two are set unions, a diagnostic of reuse. The [coordinate swap](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L31) lets the integer witness act immediately on a rational list. The earlier [test construction](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L36) still needs the width budget. The [separate width study](Width.md) tests how much of that dependence is mathematical.

## How the old proof reaches all 112

Inside the earlier price proof, exactly 12 references enter the omitted set from outside it. All come from the body of the same theorem, [`matrix_obstruction`](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbFoundation.lean#L190). None comes from its type. Five of those references are the only way in for at least one missing name.

| Reference from the old theorem | Among 112 reached through it | Reached only through it | All Tensor names lost by blocking this one edge |
|---|---:|---:|---:|
| `PatchImpliesCompression.assemblyStep` | 56 | 54 | 854 |
| `CompressionImpliesPhaseA.assemblyStep` | 32 | 29 | 345 |
| `CrossingImpliesPatch.assemblyStep` | 17 | 15 | 480 |
| `Recut.assemblyStep` | 7 | 4 | 448 |
| `Scale.exists_large` | 3 | 3 | 3 |
| `PhaseA` and `PhaseB`, each | 2 | 0 | 0 |
| `HasCompression`, `PatchRule`, `CrossingRule._proof_1`, `PhaseA._proof_1`, `PhaseB._proof_1`, each | 1 | 0 | 0 |

Of the 112, 105 are reached through a single entry and seven through multiple entries. Counts in the second column overlap. The 54 unique to the patch-to-compression step span multiple revisions and differ from the 54 that leave at Schedule.

Blocking all twelve references together leaves 2,700 of the original 5,250 names. This deliberately leaves the old proof incomplete. Of the other 2,550, the checked direct construction **uses 2,438 again**. Within this group 1,922 return through the two scheduled runs alone, 465 through descent alone and 51 through both. That leaves the measured 112. Deleting a whole block of the dependency graph would have overstated how much geometry we replaced.

## What reaches the receiver

The supported receiver reaches 5,254 Tensor names. The original pair accounts for 5,250. The four additional names are `Layout.Pure.res`, `Layout.rel_pi._simp_1`, `Layout.subsingleton_of_supp` and `WireGeometry.Between.eq_1`. The two downstream arithmetic examples in the checker give exactly the same Tensor sets.

Stopping at the price-pair proof while retaining its type leaves 359 names across 14 Tensor modules. The direct pair already uses 355 of them. None of the omitted 112 or the 19 names on the width paths enters through this remaining part. Its union with the direct pair has 5,142 names. This is a calculation on the two sets. The receiver in the replay still calls the original pair.

## Recheck the result

From this directory in a checkout, use Python 3.11 or newer.

```sh
python3 -I -B CheckExits.py --entries
python3 -I -B CheckExits.py --trace Grammar.Params.Plan.patch
python3 -I -B CheckExits.py --width
python3 -I -B CheckExits.py --receiver
```

The [checker](CheckExits.py) reconstructs the [joined project graph](Replay.md), verifies the 112 exact names against the loaded matrix comparison, and tests the two unions for each consumer. A trace accepts an exact full or abbreviated name from the [interviews](ExitInterviews.md). In the output, ↝ indicates a type reference and → a reference outside the type. The [table](Exits.tsv) records all 234 incoming references in the original proof, including 83 type references and three constructor self-links. It gives the direct users in the last proof before each exit, too. The source comparisons explain the mathematical changes. The graph verifies the paths between declarations.
