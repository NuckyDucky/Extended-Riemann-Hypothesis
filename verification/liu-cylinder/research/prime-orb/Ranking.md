# Poems, chapters, novels and epics in the price pair

[Open the offline explorer](Explorer.html) · [Theorem ranking](Ranking.tsv) · [Owner totals and imports](RankOwners.tsv) · [All declarations](Mapping.tsv) · [Proof guide](Mapping.md) · [Examples by module](MappingGuide.tsv) · [Reproduce](Ranking.py)

The map of `OrbArithmetic.price_pair` contains **3,555 Tensor theorems**. Two questions give different leaders. For a result that combines substantial support with wide reuse, start with the header check `fast_headerCodec`. For a single proof whose replacement would remove the most dependencies from this graph, start with `PatchImpliesCompression.assemblyStep`.

| Tier | Positions | Matrix only | Both | Local price only | Total |
|---|---:|---:|---:|---:|---:|
| Epic | 1–178 | 142 | 0 | 36 | 178 |
| Novel | 179–711 | 423 | 4 | 106 | 533 |
| Chapter | 712–1,778 | 885 | 3 | 179 | 1,067 |
| Poem | 1,779–3,555 | 1,521 | 6 | 250 | 1,777 |
| **All** | | **2,971** | **13** | **571** | **3,555** |

The branch columns refer to the walks from `FieldTarget.OrbMatrixInput.matrix_obstruction` and `FieldTarget.OrbPriceInput.local_product`. The 13 shared theorems belong to a larger intersection of 32 declarations. Each tier describes the measured connections within this graph. It carries no judgment about originality, quality or mathematical necessity.

## Which proof bodies account for the largest parts of the graph?

For each theorem independently, keep its statement and every reference in that statement. Omit its additional proof references and walk again from the price pair. **Cut** counts all other project declarations that become unreachable. **Tensor cut** counts just those with Tensor owners. **Support** counts the full set of earlier declarations on which the theorem depends, even those also used elsewhere. The old and new columns give overall ranks before and after adding the cut measure.

| Cut rank | ID | Theorem | Support | Cut | Tensor cut | Old | New | Tier |
|---:|---:|---|---:|---:|---:|---:|---:|---|
| 1 | 73244 | `Diagonal.PatchImpliesCompression.assemblyStep` | 1,180 | 852 | 852 | 2,260 | 926 | Chapter |
| 2 | 62975 | `Diagonal.Grammar.Params.Plan.compress` | 1,133 | 781 | 781 | 2,548 | 1,238 | Chapter |
| 3 | 6647 | `Diagonal.Host.assemblyStep` | 1,144 | 673 | 513 | 2,262 | 928 | Chapter |
| 4 | 18040 | `Diagonal.Grammar.Params.Plan.advance` | 1,056 | 641 | 641 | 2,501 | 1,206 | Chapter |
| 5 | 48513 | `WireGeometry.PriceGeometry.assemblyStep` | 631 | 538 | 74 | 1,176 | 248 | Novel |
| 6 | 3180 | `Diagonal.CrossingImpliesPatch.assemblyStep` | 596 | 477 | 477 | 2,293 | 950 | Chapter |
| 7 | 65907 | `WireGeometry.shifted` | 480 | 464 | 1 | 859 | 255 | Novel |
| 8 | 77224 | `Diagonal.Recut.assemblyStep` | 1,279 | 446 | 446 | 2,257 | 927 | Chapter |
| 9 | 64268 | `Diagonal.CompressionImpliesPhaseA.assemblyStep` | 1,210 | 343 | 343 | 2,259 | 928 | Chapter |
| 10 | 41220 | `Diagonal.PhaseA.final` | 1,209 | 342 | 342 | 2,544 | 1,240 | Chapter |
| 11 | 31184 | `Diagonal.Host.Sim.Session.diagonal` | 1,020 | 310 | 177 | 2,550 | 1,243 | Chapter |
| 12 | 420 | `Diagonal.Host.verifier_count` | 834 | 239 | 106 | 1,903 | 678 | Novel |
| 13 | 2200 | `Diagonal.Host.state_count` | 729 | 223 | 90 | 2,155 | 919 | Chapter |
| 14 | 73375 | `Diagonal.Host.passed_iff` | 716 | 207 | 74 | 1,968 | 852 | Chapter |
| 15 | 18379 | `Diagonal.HasPanelCert.assemblyStep` | 273 | 205 | 205 | 2,486 | 1,141 | Chapter |

* **For compression**, 852 of the 1,180 supporting declarations disappear when the implication from patches to compression is supplied. The other 328 remain reachable through the retained statement or other paths. This theorem has few callers because it assembles a large construction for a narrow purpose.
* **For the largest support**, `Recut.assemblyStep` turns compression into the second approximation stage. Its 1,279 supporting declarations lead the field, but 833 stay reachable. It has just one direct user.
* **For removing Tensor dependencies**, sort by `tensor_cut`. Supplying `WireGeometry.shifted` removes 464 project names but only one Tensor name. The owner of a theorem does not determine the owners of its dependencies.

These are hypothetical graph changes. A replacement still has to prove the same statement, and its own references may restore part of the count. Individual cuts can overlap and cannot be added to predict a joint cut. The 2,712 zero cuts mean every earlier dependency stays reachable after that one change.

## Which results combine scale and reuse?

Names below and in the cut table omit `OAI.NumberTheory.Transcendence.Tensor.`. Use the ID to join the ranking to the map.

| Rank | ID | Theorem | Why it scores highly |
|---:|---:|---|---|
| 1 | 58550 | `Diagonal.Scale.fast_headerCodec` | Bounds the cost of checking a processor identifier, a Boolean and a pin by the scale budget B(10^9). It draws on 214 declarations and has five direct users in five modules. Each of its three component percentiles exceeds 87. |
| 2 | 56796 | `Diagonal.Codec.fast_signed` | Bounds the cost of the signed encoding at parameter n by 7n+37. Four direct uses lead to 188 downstream theorems. |
| 3 | 70244 | `Diagonal.Codec.fast_fin` | Bounds the cost of checking an index among m choices by three times the sum of the ceiling binary logarithm of m and three. It has 106 supporting declarations and 121 downstream theorems. |
| 5 | 3686 | `Diagonal.Codec.Fast.prod` | Fast encodings of costs k and l combine at cost k+l+1. Of 22 direct users, 21 come from other modules. |
| 12 | 5201 | `Layout.Pure.supply` | The highest-ranked local price theorem. A pure tensor has a supply at zero cost. This draws on 80 declarations and feeds 71 downstream theorems. |

**Follow one route.** From ID 58550, follow `parent` through 6848, 2769, 6647, 59522 and 59615 to 36476. This goes from the header through the invocation encoding, the fast verifier, the diagonal host, the matrix obstruction and price existence to the price pair. The `users` list in [Mapping.tsv](Mapping.tsv) shows alternative callers.

## How scoring works

Every percentile uses all 3,555 rows. Count the rows below the value, add half the rows equal to it, divide by 3,555 and multiply by 100. Identical measurements receive identical credit. The three scores combine as follows.

| Component | Weight | How to read it |
|---|---:|---|
| Scale | 30% | Percentile of `support`, the number of distinct project declarations reached by following references from the theorem. |
| Impact | 30% | Average of `downstream_pct` and `cut_pct`. The first uses distinct project theorems reached in reverse, passing through definitions too. The second uses the project cut with the theorem type retained. |
| Matrix magnitude | 40% | Weighted average of the four connection percentiles below. |

For magnitude, give the percentile of direct users 40% and the percentiles of consuming owners, cross-module users and direct importers 20% each. Their effective contributions to the overall score are 16%, 8%, 8% and 8%. These editorial weights give connections the largest combined share while limiting the import proxy to eight percentage points. The measures overlap deliberately. A caller in a new module can increase both reuse and breadth.

* **Direct users** count distinct declarations referencing this theorem through their type, proof or definition. Repeated mentions by one caller count once. `Diagonal.BoundCore.v_B` (3843) rewrites a scale budget in the numerical grading system. Its 94 direct users lead this measure.
* **Consuming owners** count the distinct modules of these users, including the defining module if it has a caller there. `Layout.pure_const` (40373) shows that a constant tensor is pure. Its users span 16 other owners plus its own.
* **Cross-module users** count only direct callers outside the defining module. The table also reports `cross_owners`, the number of distinct other owners, without giving that closely related count extra weight.
* **Direct importers** count distinct other modules among the 94 explicitly importing the defining module. Eight import `Diagonal.DSLLogic`, the highest count. Its 108 ranked theorems share this proxy. A direct import establishes access at module level. To measure actual references use the declaration links. For example, 93 direct users of `v_B` are outside its module even though none of the 94 modules directly imports its owner. References may pass through intermediate imports or come from elsewhere in the project.

**Sensitivity.** The original score gave the full 30% impact weight to downstream reach. Splitting that weight equally between reach and cut changes the tier of 929 theorems. Of the original 178 Epics, 125 remain Epics. The columns `original_score`, `original_rank` and `original_tier` preserve the original calculation. For an example of broad downstream reach with zero cut, `Layout.equivalence` (77080) records that the relation at each site is an equivalence relation. It reaches 1,208 project theorems, including 274 Tensor theorems, and moves from rank 360 to 757.

**Ties.** Rank is one plus the number of strictly higher scores. Epic requires fewer than 5% of rows ahead, Novel fewer than 20%, Chapter fewer than 50%, and Poem covers the remainder. Apply those tests in order. A tied block stays together even at a cutoff. The script compares integer numerators and orders ties by full Lean name. The saved score displays six decimal places. There are 2,915 distinct scores. The `cut_rank` column uses the same competition ranking on raw project cut counts.

## Scope and checks

The [map](Mapping.md) contains 8,455 project declarations after stopping at the 29 residents. Of these, 5,250 have Tensor module owners. The 3,555 theorem-flagged rows include private names, generated proofs and structure projections. The 1,695 remaining Tensor declarations still participate in the walks. Neither traversal counts the starting theorem itself. Multiple paths and cycles cannot inflate the count. The columns `tensor_support` and `tensor_downstream` give Tensor-only subtotals. The parent ID and depth record one shortest path to the root and its length in edges.

The ranked theorems supply 8,867 distinct caller–theorem pairs within the full 8,455-row map, including 4,166 across module boundaries. The import measure has its own scope of 94 modules and 161 distinct directed pairs. [RankOwners.tsv](RankOwners.tsv) lists these importing modules in `importer_names`, the tier counts and the first-ranked theorem ID per owner. `Robust.Spec` has six mapped declarations and no ranked theorem, so its leader cell is empty.

Run from this directory with Python 3.11 or later.

```sh
python -B Ranking.py
python -B Ranking.py --write
python -B Ranking.py --all-cuts --source-root /path/to/pinned/Lean/source/root
```

The first command regenerates the map in memory from the sealed graph, checks direct and reverse links, reads the archived `orb-reinforce28/clients-Final/imports.tsv` through [Verify.records](Verify.py), then compares both ranking tables byte for byte. The second rewrites just those tables.

For each cut the script assigns one bit to the theorem under consideration. It propagates all bits together from the root. Type references pass every bit, and other references suppress just the bit belonging to the caller under test. At the end, absent bits identify the lost declarations. The default check also compares 33 individual graph walks including the largest 15 cuts. With `--all-cuts`, the individual checks cover all 3,555 cases.

The optional source root contains the `OAI/` directory. The source check compares each module against its SHA-256 in [upstream.tsv](orb-arithmetic27/rate/upstream.tsv), then compares direct header imports against the archived pairs. All 94 hashes, 161 import pairs and 3,555 individual cut sets matched for this snapshot. These checks concern recorded graph structure. They do not replay Lean or certify independent replacements.
