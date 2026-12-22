# Sparse split-prime sums on Lean 4.37.0

[GreenGridTail.lean](GreenGridTail.lean) gives the conditional zero bound.
Fix a Galois number field $F$ over $\mathbb{Q}$ and an integer $r\ge 3$.
For arbitrarily large positive integers $n$, suppose the sum of the positive
parts of the centered split-prime cell scores, weighted by cell width,
over multiples of $n$ in $[n^2,n^r)$ is bounded by a constant depending
only on $F$ and $r$. Then every zero with real part below one has real
part at most $1/2+1/r$. At $r=3$ the ceiling is $5/6$.
The arithmetic bound is a hypothesis. See `tail_iff` for the quantifiers
when all endpoint powers are allowed.

[GreenGridHead](GreenGridHead.lean) controls the part before the square.
[GreenGridRelative](GreenGridRelative.lean) connects the grid tests with
[the four-class condition](GreenFourSupply.lean) and
[the fractional criterion](GreenMixFraction.lean).

## Verification scope

The local Lean 4.37.0 checks reused compiled dependencies. The grid
checks covered 12 sources, 54 axiom reports and 13 declaration walks.
The mix checks covered 37 mix sources with 105 reports and three earlier
sources with 19 reports. Reported axioms in these checks were confined
to `propext`, `Classical.choice` and `Quot.sound`. Three earlier dependencies
had linter warnings (GreenMeanMark, GreenStationary and GreenActivationFive).
This publication has no clean rebuild or independent kernel replay.

## Imports

Use flat module names and compile [the new sources in order](modules.txt)
into a private library on LEAN_PATH. The list assumes the existing project
modules below, their dependencies, Mathlib and Batteries are already built.
[GreenOffsetTransfer](GreenOffsetTransfer.lean) imports
[GreenActivationFive](GreenActivationFive.lean), which needs the Lean 4.37
port of the external OpenAI arithmetic comparison modules under
`OAI.NumberTheory.ExtendedRiemannHypothesis`. See the [upstream license](../../../public-comparison/UPSTREAM-LICENSE).
The external library is separate. A declaration walk and a module import
graph answer different questions about dependencies.

### Existing project sources

- [AllFieldGreenRanks](../../../../verification/stable-all-field-green-ranks/source/AllFieldGreenRanks.lean)
- [AxisColorCells](../../../../verification/cylinder-channels/comparison/axis/source/AxisColorCells.lean)
- [AxisLayer](../../../../verification/cylinder-channels/comparison/axis/source/AxisLayer.lean)
- [AxisMean](../../../../verification/cylinder-channels/comparison/axis/source/AxisMean.lean)
- [CylinderPrimePairArithmetic](../../../../verification/stable-cylinder-readouts/source/CylinderPrimePairArithmetic.lean)
- [DedekindCenteredPrimeArea](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindCenteredPrimeArea.lean)
- [DedekindCyclicZetaDescent](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindCyclicZetaDescent.lean)
- [DedekindRelativePrimeArea](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimeArea.lean)
- [DyadicCellArea](../../../../validation/dottie-score/dedekind-mixed-theta/DyadicCellArea.lean)
- [DyadicWindowArea](../../../../validation/dottie-score/dedekind-mixed-theta/DyadicWindowArea.lean)
- [FieldPolynomial](../../../../verification/cylinder-channels/comparison/source/FieldPolynomial.lean)
- [GaussianSharpMangoldt](../../../../verification/heat-landau-application/GaussianSharpMangoldt.lean)
- [GreenCentered](../../../../verification/liu-cylinder/research/hankel/GreenCentered.lean)
- [GreenDilation](../../../../verification/liu-cylinder/research/hankel/GreenDilation.lean)
- [GreenJoin](../../../../verification/liu-cylinder/research/hankel/GreenJoin.lean)
- [GreenMoments](../../../../verification/liu-cylinder/research/hankel/GreenMoments.lean)
- [GreenOperators](../../../../verification/liu-cylinder/research/hankel/GreenOperators.lean)
- [GreenOverlap](../../../../verification/liu-cylinder/research/hankel/GreenOverlap.lean)
- [GreenPaint](../../../../verification/liu-cylinder/research/hankel/GreenPaint.lean)
- [GreenProjection](../../../../verification/liu-cylinder/research/hankel/GreenProjection.lean)
- [MemeTriad](../../../../verification/liu-cylinder/research/hankel/MemeTriad.lean)
- [NonCMFieldRelativeArea](../../../../verification/stable-field-results/source/NonCMFieldRelativeArea.lean)
- [OrbitAny](../../../../verification/cylinder-channels/comparison/source/OrbitAny.lean)
- [PaintBlock](../../../../verification/liu-cylinder/research/hankel/PaintBlock.lean)
- [PaintBlockFit](../../../../verification/liu-cylinder/research/hankel/PaintBlockFit.lean)
- [PrimeHornAllRanks](../../../../verification/stable-prime-horn-all-ranks/source/PrimeHornAllRanks.lean)
- [PrimeHornMarkerQuadrature](../../../../validation/prime-cylinder/PrimeHornMarkerQuadrature.lean)
- [PrimeHornOutsideIn](../../../../verification/stable-prime-horn-all-ranks/source/PrimeHornOutsideIn.lean)
- [RecursivePaint](../../../../verification/liu-cylinder/research/hankel/RecursivePaint.lean)
- [RelativeMass](../../../../verification/cylinder-channels/comparison/source/RelativeMass.lean)
- [SexticRootWindowAnalyticBridge](../../../../verification/stable-sextic-root-window/source/SexticRootWindowAnalyticBridge.lean)
- [SexticTraceArea](../../../../verification/stable-prime-horn-all-ranks/source/SexticTraceArea.lean)
- [SignedPrimePairCount](../../../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairCount.lean)
- [SplitPrefix](../../../../verification/cylinder-channels/comparison/source/SplitPrefix.lean)
