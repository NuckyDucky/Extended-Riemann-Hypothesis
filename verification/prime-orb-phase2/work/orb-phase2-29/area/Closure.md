# Signed area at both entrances to the energy price

**GOOD NEWS.** Both local Lean endpoints have the exact type of `@OrbArithmetic.price_pair`. The focused proof replaces `Map.area_cons_closed` through both routes to the pair. The wider proof replaces all 18 previously reached elementary area, wedge and negated-sum lemmas listed in [Paths.py](Paths.py). The actual rational definitions and the actual real planimeter are imported. Arithmetic and network construction elsewhere still use the earlier argument.

## Normalization and closure

[PrimeOrbSignedArea29.lean](PrimeOrbSignedArea29.lean) imports only `OrbPlanimeter` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk`. For rational increments \(x_1,\ldots,x_n\), take \(z_i=o+\iota(\sum_{j\le i}x_j)\), where \(o\in\mathbb R^2\) is arbitrary and \(\iota\) acts by rational casts. Write \(R_o\) for `PrimeHorn.Planimeter.closedArea z n`, including the edge from \(z_n\) to \(z_0\). The equality works for open increments as well as a closed walk.

| Quantity | Exact value in real coordinates |
|---|---|
| \(2\,\mathrm{edge}(\iota x,\iota y)\) | \(\iota(\mathrm{Map.wedge}(x,y))\) |
| \(\mathrm{skew}(\iota x,\iota y)_{01}\) | \(4\,\mathrm{edge}(\iota x,\iota y)\) |
| \(2R_o(a)\) | \(\iota(\mathrm{Map.area}(a))\) |
| \(\mathrm{chordSum}(z,n)\) | \(4R_o(a)=2\,\iota(\mathrm{Map.area}(a))\) |

Peel off the first step by keeping both closing chords. Direct expansion gives
\[
 R_o(x::a)=R_{o+\iota x}(a)+\mathrm{edge}(\iota x,\iota(\sum a)).
\]
Induction gives the factor of two and hence translation invariance. If \(x+\sum a=0\), the edge vanishes. Cancel the change of origin and use injectivity of the rational cast to obtain `SignedArea.close`. This is the exact rational supplier used below. The commutator formula is a companion theorem. Its extra matrix structure is unnecessary for the graft.

For any list of paths, flattening gives the area of the list of their displacements plus the sum of their internal areas. A path of displacement \(x\) can therefore replace any single step \(x\) in an arbitrary open list with exactly its internal area as correction. Closing the added path with \(-x\) recovers the exact private `Patch.Network.Joint.area_subst` type. Rotation of a closed split and sign change under reversing order are also proved. [PrimeOrbAreaMatrix29.lean](PrimeOrbAreaMatrix29.lean) gives determinant covariance for arbitrary rational two-by-two matrices, including singular matrices. A simultaneous sign change preserves area. The proof of deletion of zero steps uses the flattening formula with empty and one-step paths.

## Where closure enters

The two routes can be traced separately in [Paths.tsv](Paths.tsv). Names refer to the original consumers.

* **Grafting.** In `PatchNetwork.lean` lines 184–207, the second network has a closed list. Deleting its initial opposite step and substituting the rest into the first network gives `Joint.disk` and `Joint.good`. Both decoder finish and decoder fork use this. The fork and expand routes meet at `edge_expansion`, then at the private `Polygon.Approx.exact_expansion`. The other descendants supply `Polygon.Small.thin` and `Polygon.Approx.of_thin`. All are needed in the energy descent.
* **Slots.** In `DiskRouting.lean` lines 260–272, `Map.Route.Partial.insert` deletes one initial step from **each** of two closed flows, then uses closed concatenation. This feeds `Map.exists_routing`. Contraction supplies `SparseGenus.assemblyStep` used in `Slots.pointwise` and `Slots.contradiction`. Routing also feeds `HasOpenLift.assemblyStep` directly in the latter. See `OrbSlots.lean` lines 58–61 and `OrbMissing.lean` lines 55–61 and 135 onward. Replacing only the graft leaves this second dependency intact.

These routes meet at `Dense.fixed_by_energy`. The replacement preserves the role of `Slots.windows` and the later separation argument. It gives no independent supplier of the separators, panel construction, packing, compression, simultaneous height or list-length bounds.

## Two checked substitutions

| Local endpoint | Change | Reachable declarations including root | Excluded | Required | Missing |
|---|---|---:|---:|---:|---:|
| [AreaReplay.pair](PrimeOrbAreaConsumers29.lean) | One closure input and all 30 affected consumers | 93,649 | 77 | 53 | 0 |
| [AreaFull.pair](PrimeOrbAreaFull29.lean) | 13 direct elementary inputs plus the private area substitution | 93,647 | 160 | 132 | 0 |

The first route checks the exact old statement for each replacement, with a direct proof for the private substitution and 29 ordinary theorem proofs using existing proof terms as templates. The second route also changes existing types and definition bodies where required. It rechecks 92 theorems and three definitions in dependency order using `Lean.addDecl`. The three definitions are the auxiliary recursor body for `Map.Minor.rows`, the panel certificate and the grid slab. The old types of several grid lemmas still referred to the original slab. Replacing only theorem bodies would leave old paths. Five additional elementary lemmas disappear when their former callers are replaced, giving 18 removed elementary names in all. See [PathsWide.tsv](PathsWide.tsv).

Both checks walk every type and value reachable in the local kernel environment. They require the planimeter definitions and new suppliers, exclude the old consumers and preserve the exclusions of the local energy audit. Focused audit and wider audit report their counts. [Focused axiom report](../../../reports/orb-phase2-29/area/PrimeOrbAreaConsumers29-2.log) and [wider axiom report](../../../reports/orb-phase2-29/area/PrimeOrbAreaFull29-2.log) list only `propext`, `Classical.choice` and `Quot.sound`. The earlier failed development logs concern superseded sources. `AreaReceipts.json` binds the six successful checks to their source and object hashes and exact ordered libraries.

These are focused Lean 4.37 checks against pinned imports. The adapted terms preserve much of the original proof architecture. The count of removed names measures dependency replacement only. It measures neither a reduction by that number of mathematical arguments nor elimination of the missing-patch construction. No independent full-environment rebuild was run.

## Sources and reproduction

* The offline route lists come from the published joined comparison under `work/prime-orb-release28/docs/preprints/2026-12-28`. Run `python -I -B Paths.py` with optional `--wide` from this directory. The graph guides selection. The new local Lean checks establish the actual endpoint dependencies.
* The old consumers use OpenAI math, Apache-2.0, revision `0a7d702ba75db81ba09de7600adeefcd637588c1` under `L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal` and local Prime Orb sources. The real edge and commutator definitions come from `work/orb-reinforce28/CylinderPlanimeter.lean` and `OrbPlanimeter.lean`, loaded via `PlanimeterPin.json`.
* Use the shared single-source checker and the `Libraries` array in each receipt for the corresponding file. The import order is signed area, then either consumers and focus audit, or matrix, full consumers and full audit. `CheckInputs.json` and `CheckFullInputs.json` contain the exact project-library order for importing the two endpoints.
* The refreshed focused workflow and wide workflow matched revision `4d5f55fe057f4659738053f71b7ff32ad7364d86cbc64f022abdfded4f0e5ef4`. The [focused catalogue audit](AreaReplayCatalogueAudit.json) and [wide catalogue audit](AreaFullCatalogueAudit.json) reached 93,648 and 93,646 dependencies excluding the root. Both report a complete graph, zero missing, all requested paths found, the requested forbidden paths absent, and the three standard axioms. Both also report back edges at core structures and constructors. These counts agree with the direct local traversals. The separate [quaternion comparison](Quaternion.md) starts from the wider route.
