# Commutator selection and the cylinder

This directory records a Lean 4.35 assembly of the project's supplied ERH statement and its consequences for the cylinder. The proof uses substantial external results. The scope of each input matters when comparing approaches.

## From the project to a prime test

* [CommutatorSums](source/CommutatorSums.lean), [CommutatorSelect](source/CommutatorSelect.lean) and [CommutatorField](source/CommutatorField.lean) implement the subgroup test.
* [PositiveSelection](source/PositiveSelection.lean) allows nonnegative real part of the real-axis residue sum. [NonidentityResidues](source/NonidentityResidues.lean) and [NonidentitySelect](source/NonidentitySelect.lean) remove the identity and select a surviving element.
* [NonidentityField](source/NonidentityField.lean) turns a field zero away from the critical line into excess on that test. [CommutatorComparison](source/CommutatorComparison.lean) compares the arithmetic upper bound and geometric lower bound. [DerivedReceiver](source/DerivedReceiver.lean) connects the result to the project's tower and descent.
* [DerivedComparisonERH](source/DerivedComparisonERH.lean) supplies the two OpenAI intermediate bounds and concludes `FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh : ExtendedRiemannHypothesis.Statement`. Its abelian input uses the project's rational Dirichlet result. The [compiled dependency trace](evidence/assembly.json) includes the positive control for the selector and checks the listed final declarations for absence. The [separate receiver trace](evidence/derived.json) describes the conditional step.

## Returning to the cylinder

[FieldGrowth](source/FieldGrowth.lean) and [FieldPolynomial](source/FieldPolynomial.lean) apply the logarithmic derivative method to the mixed-signature field estimates. [SplitCorrection](source/SplitCorrection.lean) and [SplitPrefix](source/SplitPrefix.lean) recover the prime prefixes. [SharpPairs](source/SharpPairs.lean) controls weighted squares, peaks and areas. [SharpAssembly](source/SharpAssembly.lean) records field equivalences and applies them to the degree-24 cylinder. [SharpSameWindow](source/SharpSameWindow.lean) gives score and twice-square area bounds on the same sufficiently late windows.

[TriangularPairs](source/TriangularPairs.lean) and [VaryingSelection](source/VaryingSelection.lean) use positivity after summation over distance cutoffs. [CutoffSchedule](source/CutoffSchedule.lean) ties the changing left endpoint to the integer cutoff. [FarContinuity](source/FarContinuity.lean) and [BaireWidths](source/BaireWidths.lean) state the stability and fixed-width arguments separately. [FarExact](source/FarExact.lean) assembles them. For any $0<\epsilon<1/2$ the good fixed widths are dense in $(0,1)$. For any chosen good width and every start threshold, there is a later $U$ with the signed distant integral strictly below $3e^{\epsilon U}/4$ at separation greater than $\lfloor e^{\epsilon U}\rfloor$. This is a one-sided upper bound on a signed integral.

The reverse implications permit cross-checks. The unconditional applications above share analytic inputs, so counting the implications as independent proofs would overstate the evidence.

## Evidence and repeatability

Run `python3 -B -X utf8 verify.py` here to check the source hashes, declaration reports and replay records. The [module manifest](evidence/modules.json) identifies the source and object hashes and [Lean reports](evidence/lean-reports.txt) contain the actual axiom outputs. `--mathlib` rebuilds and kernel-replays only the dependency-closed Mathlib subset. `--linked` rebuilds and replays this whole directory with the project's previous proof objects and the pinned comparison library already on LEAN_PATH. Use the project's Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The local checks replay each new object into its imported environment. A source check by itself does not perform a Lean replay.

The trace can be regenerated from those compiled roots with `python3 audit/dependencies.py --lean-path "$LEAN_PATH" --module DerivedComparisonERH --target FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh --positive-control FieldTarget.PrimePairs.PositiveSelection.selects --label local`. Its search follows declaration dependencies, including proofs. The stored excerpts omit the long per-module counts.

## Attribution

The upstream source is [OpenAI math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). The public [port recipe](../../public-comparison/) pins the upstream build. The modified selection arguments identify their source files in their headers. Those headers retain the original build directory reference. The distributed copy of the upstream license is [UPSTREAM-LICENSE](UPSTREAM-LICENSE).
