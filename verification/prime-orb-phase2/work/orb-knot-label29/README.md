# Discriminant −23 cylinder marks

The earlier overlap proof already evaluates cubicRootCount 47 = 0 and cubicRootCount 59 = 3 during PrimeHorn.PrimePair.strict_saving_47_59. The counts are local steps of that proof. `References.json` compares the three relevant source and compiled-object SHA256 values to the verified unified manifest.

At every prime except 23 the arithmetic bridge identifies the decoded trace as the displayed root count minus one. PrimeHorn.signedPrimeCoefficient is its negative. The root count uses x³ − x − 1 over the residues from zero through p−1. The coefficient itself has no log factor. The separate discriminant23PrimeLogWeight includes log p.

The [consumer](PrimeOrbKnotLabel29.lean) targets the following values uniformly in P : PlaceChoices. No choice of places appears in the numerical result.

| p | Roots from the finite residue check | Signed coefficient | Suggested center for r = 1/2 |
|---|---|---|---|
| 29 | none | +1 | 29/2 |
| 31 | none | +1 | 31/2 |
| 47 | none | +1 | 47/2 |
| 59 | 4, 13, 42 | −2 | 59 |
| 71 | none | +1 | 71/2 |
| 73 | none | +1 | 73/2 |

The residue lists were computed directly. The Lean proof targets their counts. For the positive 71 mark the candidate interval is (35,36). For the negative 59 mark it is (117/2,119/2). In each case there is one interior point on the half-integer grid. Geometry and absence of downward knots belong to the separate consumer.

Current status is a queued application. The reference evidence above is independent of that pending check.
