# Source and verification notes

These proofs are part of Nick Scott's Prime Orb research. The reconstruction starts from the sources in revision bf12ff6c01296195b888524af7e7e28a5e844ad5 of this repository. We use and adapt definitions and proofs from [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) under the [Apache License 2.0](../../vendor/openai-math/lean/LICENSE). See the [Prime Orb notice](../liu-cylinder/research/prime-orb/NOTICE.md), the [archive credits](../../standalone/NOTICE.md) and the [port sources](../finite-grid-437/source/README.md) for the original credits and licenses. The replay driver follows the repository replay and the LeanChecker implementation by Kim Morrison and Sebastian Ullrich.

## Reading the ledger

[Sources.tsv](Sources.tsv) has one line per module. Its six fields are the module name, group, source, port method, original SHA256 and compiled source SHA256. The last digest identifies the source text given to Lean. The separate build.tsv records the digest of each compiled object. The tags @archive, @openai and @landau refer to the repository archive, the pinned OpenAI Lean sources and the pinned Landau sources. A dash in the method column indicates that the port step leaves the input unchanged.

| Group | Modules | Contents |
| --- | ---: | --- |
| shared | 1416 | Project inputs assembled by the established port machinery |
| original | 11 | Modules from orb-arithmetic27 |
| new | 6 | Modules from orb-reinforce28 |
| extra | 13 | Other repository modules listed individually in the ledger |
| proof | 34 | The sources in this directory, including the import check |

Of these, 77 modules belong to the OAI namespace. The workflow checks for OAI module names containing Tensor or Price in the plan and in the actual imports. The driver also excludes selected historical price, separation and matrix declarations in the proof traversal. These tests concern the stated roots. They do not determine the origin of a method or establish the independence of different results.

## Proof sources

The historical files cited below are in [orb-arithmetic27](../liu-cylinder/research/prime-orb/orb-arithmetic27), [orb-reinforce28](../liu-cylinder/research/prime-orb/orb-reinforce28) and [ordered23](../liu-cylinder/research/ordered23), unless otherwise indicated. The new files select the lemmas used here and give the indicated extensions. Each file in [proofs](proofs) contains the complete text used for that module.

| Files | Source and role |
| --- | --- |
| TurnScaleBounds | Lower prime cutoff and escape from OrbPullback |
| TurnGeometry | Variation, prime cuts, saturation and scale realization from ArcRegular, RayCut, RayCount, WidthRealize, WidthImage, WidthCofinal and OrbGapSlope |
| Swap, TurnClass | Permutation counts, squared turn row, band identity and exceptional volume. Uses OrbLink, OrbStrip, ArcCenter, ArcMass, ArcVolume and the conjugacy argument of OneTurn |
| TurnIntegral | Translation and finite summation from ArcBand, RayCut, RayCount, WidthSwap and WidthInterchange |
| TurnMoving, TurnMean | Fixed-width prime estimates following BandRates, the geometry of MovingBand and the fixed-error mean argument |
| VolumeKernel, TurnCells | Weight integration, cell volumes and the exact core sum |
| TurnBounded | The lift and real-span definitions from the Phase II integer walk, followed by the bounded-coefficient comparison |
| Area, IntegralSextant, TripleSplit, PerrinMass | Plane identities and the Perrin trace calculation using the ordered cubic and TurnCriterion |
| WindingIdeals, WindingSign, WindingBase, WindingPlanes, WindingMin, WindingRead, WindingPrice | Quadratic forms, winding, congruences, ideal classes, the shell and its converse using EllipseReduction |
| TurnPaint | Multiplicity on the second ellipse and equality of the arithmetic and volume weights |
| TurnLocal, TurnSquare, TurnRaw, TurnFront | Local integral equivalence, positive-part bounds, reciprocal rearrangement and left endpoint selection. The length estimate follows RateLength |
| TurnRays, TurnExact, TurnFlat | Reciprocal estimates, strictness in the weighted square and the logarithmic measure of the core. The buffer gives a quantitative loss of length |
| TurnShift, TurnPair | Shifted positive squares and signed tests, including the exact comparison of two adjacent shifts |
| TurnPacking | Minimum lengths and arbitrary bands, after RateLength and the band restriction in ArcRegular. Equivalence with the count of intervals on which excess persists |
| TurnCheck | Checks the main import list for excluded modules |
| TurnSlack | Summation on successive unit intervals, thresholds for the first interval and arbitrary windows, and the conditional sextic comparison. This second root imports TurnFront and TurnFlat |

[Queries.json](Queries.json) gives the axiom requests in source order. The explicit endpoint list and exclusions appear in [ReplayTurn.lean](ReplayTurn.lean). The dependency traversal follows the declarations named in the actual axiom reports.
