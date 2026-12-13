# Commutator selection and the cylinder

This directory records a Lean 4.35 assembly of the project's supplied ERH statement and its consequences for the cylinder. The proof uses substantial external results. The scope of each input matters when comparing approaches.

For the half-integer examples beginning at the pole, the exact prime product, and the return to L-functions, see [Reading a number from a theorem](Applications.md).

For the all-exponent rounding theorem, the zero case, and the fixed-center pole test, see [Which exponents can we use?](Exponents.md).

The [isolated positive-scale variant](positive/README.md) proves [CylinderAny.supplied_erh](positive/source/CylinderAny.lean#L14) using the physical exponent zero and a positive auxiliary exponent at the same prime center. Of [1,156 source inputs](positive/evidence/sources.json), the change affected 44 upstream and 66 project modules. [The rebuild](positive/evidence/build.json) records 324 project axiom reports. The [trust-zero replay](positive/evidence/replay.log) checked 167,349 reachable declarations across 5,601 modules in an empty kernel environment and confirmed the [type and proof body](positive/evidence/replay.json).

Two [further all-field proofs](positive/README.md#four-proofs-of-the-same-statement) use the [fixed gain ceiling](Gain.md). [GuardedCylinder](positive/source/GuardedCylinder.lean#L143) uses the signed matrix at degree 24, the twelve-class decoder, Super Zeta observations and two-moment certificates. Its [trust-zero replay](positive/evidence/guarded-replay.log) checked 167,549 declarations from 5,624 modules. The [dependency trace](positive/evidence/guarded.json) found all 50 required names and none of the 159 excluded names. [Nine paths](positive/evidence/values.json) also check direct references in proof bodies.

[OrbitResidues](positive/source/OrbitResidues.lean#L69) sums the vanishing residues over a stabilizer. Its [trust-zero replay](positive/evidence/uniform-replay.log) checked 130,783 declarations from 4,169 modules. Relative to CylinderAny, the [signed proof](positive/evidence/guarded-counts.json) and the [residue proof](positive/evidence/uniform-counts.json) each drop the same 40 upstream declaration–module pairs and add none. Each retains 21,239 pairs across 922 OpenAI modules.

[FocusedCylinder](positive/source/FocusedCylinder.lean#L166) uses the [two inverse turns](source/OrbitAnalyticTurn.lean) to fix a single direction at degree 24. [OrbitFocused](source/OrbitFocused.lean) uses a [bound on integer coefficients](source/OrbitIntegerPrice.lean) and a [forward character match](source/OrbitReciprocity.lean). The [input map](positive/Inputs.md) identifies the retained height obstruction and Hecke theory. The [two minimum integer gains](positive/source/OrbitTuned.lean) concern the particular ceiling and the requirement of an inhabited band.

The [focused trust-zero replay](positive/evidence/focused-replay.log) checked 167,132 declarations from 5,598 modules. The [trace](positive/evidence/focused.json) found 55 required names and none of the 171 excluded names. [FocusedPaths.lean](positive/FocusedPaths.lean) checks the explicit all-field formula by definitional equality and follows [13 paths in the proof bodies](positive/evidence/focused-values.json). The [comparison](positive/evidence/focused-counts.json) retains 21,049 upstream declaration–module pairs across 914 modules. It drops 190 pairs relative to GuardedCylinder and 230 relative to CylinderAny, with no additions in either comparison.

[AxisCylinder](axis/source/AxisCylinder.lean#L21) proves the same all-field statement with the original scale condition $J ≥ 100000$. Its [mean selector](axis/source/AxisMean.lean#L46) works from a single layer average. The [price proof](axis/source/AxisPriceFinite.lean#L31) supplies the product formula at the chosen embedding. The [source and proof comparison](axis/README.md) distinguishes the 1,009 OpenAI modules imported by the stock build from the 841 reached by its proof. The stock [trust-zero replay](axis/evidence/replay.log) checked 165,163 declarations across 5,525 modules.

With [narrower imports](axis/evidence/sources.json), the [second replay](axis/evidence/selected-replay.log) checked 165,163 declarations across 5,523 modules. The [selected graph](axis/evidence/selected-report.json) imports 874 OpenAI modules and reaches 19,445 declarations in 840 of them. The [path index](axis/atlas.py) gives a witness for each of those 840 modules.

[AxisSigned](axis/collision/README.md) replaces three binary fan modules and the original pulse module. The [source graph](axis/collision/evidence/manifest.json) imports 870 OpenAI modules, and the [proof](axis/collision/evidence/report.json) reaches 836 of them. Within the full proof, the implication uses 341 of those modules and the construction adds 495 more. The [separate conditional build](axis/collision/evidence/receiver.json) assumes the criterion and reaches 340 OpenAI modules from 355 imports. The [replay](axis/collision/evidence/replay.log) checked 165,134 declarations.

## From the project to a prime test

* [CommutatorSums](source/CommutatorSums.lean), [CommutatorSelect](source/CommutatorSelect.lean) and [CommutatorField](source/CommutatorField.lean) implement the subgroup test.
* [PositiveSelection](source/PositiveSelection.lean) allows nonnegative real part of the real-axis residue sum. [NonidentityResidues](source/NonidentityResidues.lean) and [NonidentitySelect](source/NonidentitySelect.lean) remove the identity and select a surviving element.
* [NonidentityField](source/NonidentityField.lean) turns a field zero away from the critical line into excess on that test. [CommutatorComparison](source/CommutatorComparison.lean) compares the arithmetic upper bound and geometric lower bound. [DerivedReceiver](source/DerivedReceiver.lean) connects the result to the project's tower and descent.
* [DerivedComparisonERH](source/DerivedComparisonERH.lean) supplies the two OpenAI intermediate bounds and concludes `FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh : ExtendedRiemannHypothesis.Statement`. Its abelian input uses the project's rational Dirichlet result. The [compiled dependency trace](evidence/assembly.json) includes the positive control for the selector and checks the listed final declarations for absence. The [separate receiver trace](evidence/derived.json) describes the conditional step.

## The signed determinant at degree 24

I use the [spire reading](source/SpireTower.lean#L38) to recover the turn density of an encoded prime label. The [relative prime comparison](source/CylinderComparison.lean) supplies the estimate for the degree-24 field through [PaintedTower.prime_input](source/PaintedTower.lean#L55). It uses the digit, price and analytic results from the [OpenAI library](../../public-comparison/). The spire decodes the label. The comparison controls the weighted prime sum.

* [DeterminantExact](source/DeterminantExact.lean#L39) clears the local denominators. [DeterminantScale](source/DeterminantScale.lean#L20) gives a common precision for all admissible dilations. [DeterminantPaintedExact](source/DeterminantPaintedExact.lean#L50) proves that testing this precision is equivalent to finding any passing precision.
* [OrientedPrimeTable](source/OrientedPrimeTable.lean#L55) puts the two prime products on separate axes. [PaintedOrientedCap](source/PaintedOrientedCap.lean#L45) recovers the direction modulo each retained prime and identifies the strict determinant test. [OrientedLift](source/OrientedLift.lean#L19) gives the signed congruences on $x-y$ and $x+y$. [PaintedTurnDet](source/PaintedTurnDet.lean#L124) also bounds ordered pairs of turns.
* [CylinderERH.estimate](source/CylinderERH.lean#L42) supplies a prime $q$ such that for every choice of scale parameters, each sufficiently late scale admits one dilation passing the strict bound for all choices of places. [CylinderERH.upper_of_small](source/CylinderERH.lean#L61) needs that estimate for just one choice. It gives Dedekind RH for the degree-24 field using the [missed-disk implication](source/PaintedTower.lean#L33) and the result for the field below.

[CylinderERH.supplied_erh](source/CylinderERH.lean#L79) has type `ExtendedRiemannHypothesis.Statement` with no remaining hypotheses. [PaintedTower](source/PaintedTower.lean#L44) starts from the rational result, uses the relative comparison below and above the degree-24 field, and descends to arbitrary number fields. [The expanded statement](source/CylinderERH.lean#L82) gives an entire function agreeing with $(s-1)\zeta_F(s)$ for $\Re s>1$, with every zero in $\Re s>0$ on $\Re s=1/2$. [The strip theorem](source/CylinderERH.lean#L88) takes a continuation differentiable away from $1$ and agreeing with $\zeta_F$ for $\Re s>1$.

I also [return to the signed prime windows](source/CylinderReturn.lean#L43) using the results for the two fields in the tower. The far integral, the score, the square blocks and eventually the signed radicals all use the same start and width.

The [spire trace](evidence/spire.json) follows `SpireReader.supplied_erh` through 433,979 declarations in 5,943 modules. It reaches the neutral spire, measured Super Zeta moments, row orthogonality, relative selector and both rebuilt comparison estimates. The [signed determinant trace](evidence/connected.json) follows `CylinderERH.supplied_erh` through 434,037 declarations in 5,951 modules, including the exact cost. Its [module replay and axiom report](evidence/lean-reports.txt#L532) use compiled imports and list only `propext`, `Classical.choice` and `Quot.sound`. [Review of CylinderERH.supplied_erh](ARGUMENT-REVIEW.md)

Run `python3 -B -X utf8 orientation_example.py` here for a [finite example](orientation_example.py) with prescribed powers and turns. For $9\mid x-y$ and $5\mid x+y$, the pair $(7,-2)$ attains determinant $45$. The pair $(19,1)$ also satisfies both congruences but costs $\log 360$. Only the first passes the strict bound $\log 46$. Neither passes at $\log 45$.

## Frobenius residues at the boundary

In [CylinderDirect](source/CylinderDirect.lean#L116) I keep the same signed estimate at degree 24. Suppose the upper field has a zero with $1/2<\Re s<1$. For $\Re s\le 1/2+16/33$ and $\Im s\ge0$, I use a covering disk on the Dottie mesh. Elsewhere I apply the relative selector at the point itself. [Both cases](source/CylinderDirect.lean#L66) force arbitrarily late scales where every painting fails at every admissible dilation. That contradicts the [common dilation](source/CylinderDirect.lean#L96).

The [other field extensions](source/CylinderDirect.lean#L40) use the exact prime multiplicities and the relative comparison. To finish the [entire-function statement](source/CylinderDirect.lean#L125), I use [Frobenius residues in a normal closure](source/CylinderDirect.lean#L22). They vanish term by term for $\Re s\ge 1$ away from $s=1$. At $1$ the regularized function has a nonzero value. [Module replay and axiom report](evidence/lean-reports.txt#L1553)

The [compiled dependency trace for CylinderDirect.supplied_erh](evidence/direct.json) reaches 166,978 declarations in 5,539 modules. It reaches the Dottie mesh, the painted turn detector, the rank divisibility bound, the exact cost, the signed determinant and the boundary argument. It reports only `propext`, `Classical.choice` and `Quot.sound`. It finds none of the listed earlier final proofs or the $7/8$ and $31/32$ edge results used in the [CylinderERH argument](ARGUMENT-REVIEW.md). The two routes share the signed estimate and substantial imported mathematics.

## Returning to the cylinder

[FieldGrowth](source/FieldGrowth.lean) and [FieldPolynomial](source/FieldPolynomial.lean) apply the logarithmic derivative method to the mixed-signature field estimates. [SplitCorrection](source/SplitCorrection.lean) and [SplitPrefix](source/SplitPrefix.lean) recover the prime prefixes. [SharpPairs](source/SharpPairs.lean) controls weighted squares, peaks and areas. [SharpAssembly](source/SharpAssembly.lean) records field equivalences and applies them to the degree-24 cylinder. [SharpSameWindow](source/SharpSameWindow.lean) gives score and twice-square area bounds on the same sufficiently late windows.

[TriangularPairs](source/TriangularPairs.lean) and [VaryingSelection](source/VaryingSelection.lean) use positivity after summation over distance cutoffs. [CutoffSchedule](source/CutoffSchedule.lean) ties the changing left endpoint to the integer cutoff. [FarContinuity](source/FarContinuity.lean) and [BaireWidths](source/BaireWidths.lean) state the stability and fixed-width arguments separately. [FarExact](source/FarExact.lean) assembles them. For any $0<\epsilon<1/2$ the good fixed widths are dense in $(0,1)$. For any chosen good width and every start threshold, there is a later $U$ with the signed distant integral strictly below $3e^{\epsilon U}/4$ at separation greater than $\lfloor e^{\epsilon U}\rfloor$. This is a one-sided upper bound on a signed integral.

[FourRoutes](source/FourRoutes.lean) proves the field equivalence with simultaneous score, square-block and distant-pair estimates on the same windows. It recovers the marked prime score for every choice of places in the original cylinder. The [equivalence trace](evidence/equivalence.json) excludes both tensor bounds and the derived assembly from the proof of `rh_iff_together`. The forward direction there takes field RH as a hypothesis. The three unconditional applications in the same file use the field result obtained above.

## The four trace coordinates

For a unit modulo 12 the four real twists satisfy $\chi=2\mathbf 1_{\ker\chi}-1$. [TraceSubfields](source/TraceSubfields.lean) realizes these kernels by subfields. [TraceMarks](source/TraceMarks.lean) represents each twisted signed trace as a difference of two degree-normalized splitting contrasts, with the quaternion axis sign restored. [TraceCut](source/TraceCut.lean) carries the resulting bound to both endpoint conventions.

[TraceGood](source/TraceGood.lean) combines the four estimates with [the earlier eight](../source/EightChannels.lean). For $0<\delta<1/1000$ and $\ell>0$ the integrated four-trace energy at the common optimal offset is at most $e^{\delta T}$ for all sufficiently large $T$. For every $B>0$ the original twelve-label escape condition holds at arbitrarily large $T$. These estimates concern the ordered, centered cylinder. Their scales and quantifiers differ from the signed shell-pair test above.

The reverse implications permit cross-checks. The unconditional applications above share analytic inputs, so counting the implications as independent proofs would overstate the evidence.

## Evidence and repeatability

Run `python3 -B -X utf8 verify.py` here to check the source hashes, declaration reports and replay records. The [module manifest](evidence/modules.json) identifies the source and object hashes and [Lean reports](evidence/lean-reports.txt) contain the actual axiom outputs. `--mathlib` rebuilds and kernel-replays only the dependency-closed Mathlib subset. `--linked` rebuilds and replays this whole directory with the project's previous proof objects and the pinned comparison library already on LEAN_PATH. Use the project's Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The local checks replay each new object into its imported environment. A source check by itself does not perform a Lean replay.

The trace can be regenerated from those compiled roots with `python3 audit/dependencies.py --lean-path "$LEAN_PATH" --module DerivedComparisonERH --target FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh --positive-control FieldTarget.PrimePairs.PositiveSelection.selects --label local`. Its search follows declaration dependencies, including proofs. The stored excerpts omit the long per-module counts.

### Independent replay from an empty environment

I checked the [assembled field theorem](evidence/fresh.json) from an empty Lean kernel environment with trust level zero. The [log](evidence/fresh.log) records 371,338 reachable declarations and 374,365 final declarations including generated constants. The root's type and proof body agree with the input. The [driver](audit/Fresh.lean) checks all resulting axioms. I include hashes for the long closure and module inventory. The ordinary verification command validates the stored report against the recorded object hash.

To repeat the kernel check, use the actual Lean binary and compiled import roots. For the field theorem run the following commands from here.

```sh
python3 -B audit/fresh_replay.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$LEAN_PATH"
python3 -B audit/fresh_modules.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$LEAN_PATH"
```

### Half-integer experiment

The [half-spectrum replay](evidence/fresh-half.json) began with an empty kernel at trust level zero. The [log](evidence/fresh-half.log) shows the same proof body after replaying the 135,865 declarations in its closure. The [precise statement](source/OddHoffman.lean) includes both residues, the band limit, joint independence of the corrected family and simultaneous selection. The proof uses the pinned joint Hoffman theorem. The pole calculation itself is in [OddHalf](source/OddHalf.lean) and [OddCutoff](source/OddCutoff.lean).

Run `python3 -B half_example.py 4096` for the [worked example](Applications.md). From the repository root use `lake env python3 -B verification/cylinder-channels/comparison/replay_spectrum.py` for the original spectral sources and the analytic proofs. Their [input manifest](evidence/spectrum.json) identifies each version. For the algebraic independence result first build the [Hoffman comparison group](../../public-comparison/) as in the public comparison workflow. In a Lake environment with that group's object directory on `LEAN_PATH`, run the following from this directory. Choose an unused output directory.

```sh
python3 -B replay_spectrum.py --hoffman --save-objects "$PWD/half-objects"
python3 -B audit/fresh_replay.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$PWD/half-objects:$LEAN_PATH" --module OddHoffman --target SuperZeta.OddScale.half_spectrum --label half
python3 -B audit/fresh_modules.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$PWD/half-objects:$LEAN_PATH" --label half
```

These examples use absolute object paths and the POSIX path separator. Include the toolchain's `lib/lean` directory for the module inventory. The ordinary spectrum workflow and the public comparison workflow use module replay.

### Recovering the real root

[Recovering the real root from the rest of the spectrum](Recovery.md) gives the formulas, commands and finite error bounds. The Dottie reconstructions use the project's spectral results and Mathlib. They do not need the Hoffman, abc or ERH inputs.

| Result | Root declaration | Empty-environment replay |
|---|---|---|
| Infinite product over the nonreal pairs | [`dottie_product`](source/OddDottieProduct.lean) | [58,357 declarations](evidence/fresh-dottie.json) |
| Two consecutive blocks determine the root | [`root_recovery`](source/OddRootRecovery.lean) | [58,532 declarations](evidence/fresh-roots.json) |
| Unknown real unit of measurement | [`scale_free_recovery`](source/OddScaleFree.lean) | [58,540 declarations](evidence/fresh-scale.json) |
| Bracket from the 180th inverse moment | [`trace_interval_120`](source/OddTraceExact.lean) | [51,606 declarations](evidence/fresh-trace.json) |
| Same bracket from the cosine series | [`dottie_interval_120`](source/OddDottieCheck.lean) | [19,794 declarations](evidence/fresh-cosine.json) |
| Shuffled individual squares and a common complex multiplier | [`shuffled_limit`](source/OddShuffledLimit.lean) | [51,514 declarations](evidence/fresh-shuffle.json) |

Each row gives the size of its own dependency closure. The closures overlap. The [two exact 110-place floor statements](source/OddFirstDigits.lean), the [two-grid equality test](source/OddTwoGrids.lean) and the [moment identities](source/OddClosure.lean) are also in the module replay. The two interval proofs are the roots of the separate decimal replays.

Run `python3 -B test_recovery.py` here for the example tests. For a fresh check of the last row using the pinned Lake environment with Mathlib, run the following commands here. Replace the module and target with the corresponding pair in the table to replay a different result. Use a new label for each report.

~~~sh
python3 -B replay_spectrum.py --save-objects "$PWD/spectrum-objects"
python3 -B audit/fresh_replay.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$PWD/spectrum-objects:$LEAN_PATH" --module OddShuffledLimit --target SuperZeta.Moments.shuffled_limit --label shuffle
python3 -B audit/fresh_modules.py --lean "$(lean --print-prefix)/bin/lean" --lean-path "$PWD/spectrum-objects:$LEAN_PATH" --label shuffle
~~~

## Attribution

The upstream source is [OpenAI math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). The public [port recipe](../../public-comparison/) pins the upstream build. The modified selection arguments identify their source files in their headers. Those headers retain the original build directory reference. The distributed copy of the upstream license is [UPSTREAM-LICENSE](UPSTREAM-LICENSE).
