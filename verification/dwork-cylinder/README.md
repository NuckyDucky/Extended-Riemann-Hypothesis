# Rubinstein guide: Dwork, CM and the original signed cylinder

Source: [A guide to reading the OpenAI proof of the Riemann Hypothesis, v1,
12 December 2026](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/openai-rh-guide.pdf),
printed pp. 5 (Alpöge comparison), 12 (Dwork tag pressure), 16 (Frobenius
normalization). Upstream: vendored OpenAI math, commit
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache 2.0).

This is an additive research checkpoint. It does not modify the accepted
finite-grid proof, its standalone export, or its historical evidence.
The new theorem bodies are candidates until the new Actions receipts pass.

## Step 1: exact weights and class normalization

- `CylinderDworkWeights.lean`: scalar Dwork and CM kernels, reciprocal
  monotonicity and size, exact difference and same-sample bound.
- `CylinderDworkMatrix.lean`: imports the existing `CylinderTwelve`
  matrix and its `row_dot`. It reads the single direction and identity
  slots, proves the signed band identity and a general finite-layer
  sum identity without assuming equal nonidentity directions.
  The row is an already-classified label; no new arithmetic
  classification is claimed.

With f(p)=(p-1)/p², c(p)=p/(p²-1),
c(p)-f(p)=1/p²+1/(p(p²-1)), between 0 and 2/p² for p≥2.
For the degree-24 residue-one row, weighted signed score is
16 times the difference of a single turn and identity reading.
The actual prime classification/normalization is in
`FrobeniusTurns`, `PaintedMatrixTurn`, `DeterminantPaintedExact`,
`MinimalCompositumScore` and `SignedPrimePairTower`; these are not
recompiled by this small Mathlib-only checkpoint.

## Step 2: exact finite-prefix transport

`CylinderDworkPrefix.lean` proves discrete Abel summation and its
inverse bound, then sums the same bound against arbitrary nonnegative
cell masses. For a sample starting at integer a≥2 with n terms,
if every weighted partial prefix through n has absolute value ≤ C,
the original signed mass has absolute value ≤ 4 C (a+n).
The terminal endpoint a+n is one past the last included integer.
This handles any finite mask by assigning zero to omitted integers.
Apply it to clipped log-cell masses without changing the sample.

## Existing suppliers to retain and next linked checks

| Route | Existing files | Exact remaining integration |
|---|---|---|
| Weight and trace | ClassDistant, TraceProjection, PrefixCorrection, PrefixDual | Use actual place labels, preserve residue-one mask and cut convention |
| Return from tensor proof | CylinderReturn, SharpAssembly, SplitPrefix, SharpSameWindow | Reuse sharp bounds; distinguish consequences of established strip results from a logically independent argument |
| Section 7 | TurnReceiver, ChannelField, SignedPrimePairArea, GaussianHistoricalCells | Bind actual cofinal budget and all field quantifiers to the new finite bound |
| Geometry | CylinderTwelve, CylinderPrimePairOverlap, CylinderGreenTrajectory, MinimalCompositumPlanimeter, AxisPricePair | Prove a price/overlap relation with the same views and context; no rank-to-price implication by analogy |
| CM | Guide p. 5, historical theta-lift reinforcement map | Compare actual divisibility rates only after matching the different prime masks, tags and objects |

An existential passing dilation in the determinant cap does not bound all
partial prefixes. The new transport takes those bounds as an explicit premise.
Neither the scalar comparison nor the matrix pairing establishes a new tag
pressure or mirror theorem. No global ERH hypothesis is used in these
Mathlib-only identities. A future linked receiver must preserve the same
window, quantifiers, primes, normalization and imported theorem dependencies.

## Verification

Push-triggered workflow `.github/workflows/dwork-cylinder.yml`, Lean 4.35.0,
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Independent jobs for
weights, prefix/area and existing matrix integration. Warnings are errors.
Every selected declaration is checked against the existing three-axiom
allowlist, then replayed with the repository's exact-object checker.
Artifacts retain source, object, hashes, compiler/version and build/axiom/replay
logs, including on failure. The workflow must pass before recording a result.
