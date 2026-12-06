# Dottie certificate reinforcement

## Status and source pin

The reinforcement modules, scoped finite-count sources, and audit workflow are published on [`audit/paper-certificate-boundary-20261205`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/audit/paper-certificate-boundary-20261205). The audit uses mathematical input sources pinned at `388230f992d2b49255e26b648716bc497be9a781` and compiles the adapters from the audit branch. No Lean execution has been performed locally.

[GitHub run 47615311154](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154), at audit commit `ec5d4d722fe263682385b25a12fa89e6c1c62bf2`, compiled all 65 pinned public inputs and the three existing scoped weighted modules. It then stopped in `DottieReinforcementCore.lean`: two triangle-inequality steps used the unavailable identifier `abs_add`. This revision replaces those two references with `abs_add_le`, the additive theorem generated from `mabs_mul_le` in [the pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean). The mathematical inequalities and certificate statements are unchanged.

That failed elaboration printed a provisional declaration containing `sorryAx`; the compiler returned failure and the audit stopped. No stage acceptance or `accepted.json` was issued, and the height-100, Hu-provider, and height-31 stages were not reached. The corrected adapters remain pending fresh GitHub compilation, axiom inspection, and independent replay. [Raw evidence](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154/artifacts/15972569026), [compiled dependency checkpoint](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154/artifacts/15973765387), and [preserved Hu input bytes](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154/artifacts/15972649133) are retained separately.

The source review found no mathematical obstruction for the supplied regions. A generic new disk interface is unnecessary: members of the existing Dottie disk family fit the proved regions, and the existing weighted completeness theorem applies to the actual continuations.

## Modules and build order

1. Compile the 65 pinned public inputs, then `DedekindWeightedDottieSamples`, `DedekindWeightedDottieCompleteness`, and `WeightedDottieForwardAudit` from `verification/stable-weighted-dottie-scope/source`, preserving those module names.
2. Compile `DottieReinforcementCore.lean`.
3. Compile `DottieLowHeightReinforcement.lean`, using the supplied signed bound through height `7/6` before either the Hu or linked quadratic-RH stages.
4. Compile `DottieHeight100Reinforcement.lean`.
5. Materialize and independently check the required Hu proof provider using `verification/hu-native/run-native-provider.sh` and the exact authenticated original export. `HuTransportedProof` is a generated proof module, not an ordinary source-file owner.
6. Compile the census-specific dependency closure for `DedekindDiscriminant23ThirtyOneCount`, using the nine documented count-only scoped files, then compile `Discriminant23FiniteClassExclusion.lean`. This stage does not use the linked quadratic-RH theorem.
7. Compile `DottieHeight31Reinforcement.lean`, including its actual linked quadratic supplier.
8. Compile `DottieCertificateReinforcement.lean`, which imports all four finite-region/exclusion modules.

This order allows the height-100 connection to be checked before a census-specific source-port issue could block the entire integration.

Every completed stage receives its own immutable `stage-acceptance/<stage>.json`, containing exact axiom reports, replay hashes, object hashes, and compiled input records. For example, a completed `LowHeight` stage remains documented if a later provider or linked stage fails. These records apply only to their named stage; whole-run `accepted.json` still requires every stage to succeed.

## Exact source ownership

- Root Lake `StableHeight100StripBand`, lines 2386–2391: `stable-ports/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Height100StripBand.lean`.
- Root Lake `StableDirectAbelianScope`, lines 2120–2125: `stable-ports/validation/prime-cylinder/DirectAbelianScope.lean`.
- The two weighted certificate modules deliberately have scoped owners outside root Lake. Their `verification/stable-weighted-dottie-scope/REPLAY.md` identifies the public import roots and separate object directory.
- No root Lake owner for `DedekindDiscriminant23ThirtyOneCount` was found. Its original source is under `validation/dottie-score/dedekind-mixed-theta/`. The nine files in `scoped-count31/` retain the finite-count proofs and remove documented downstream global-equivalence tails. `scoped-count31/provenance.json` records whole-file hashes, original Git blobs, and exact retained byte ranges; the driver verifies them before compilation.

Use the scoped weighted modules here, not the originals with additional global zero-free imports. The scoped versions retain exactly the local certificate and completeness required for these adapters.

The finite full-strip count itself still requires `discriminant23_character_ne_zero_above_seven_eighths` and its underlying continuation nonvanishing supplier. Those dependencies are retained and separately included in the axiom audit. Omitting the weighted global reverse-equivalence tail does not omit this required finite-count input. The producer name “native” refers to original-proof transport; it does not grant a `native_decide` or extra-axiom exception.

## Additional finite-region results

`DottieLowHeightReinforcement.lean` uses the existing explicit signed bound on `0 < Re w < 1`, `|Im w| ≤ 7/6`. It derives quadratic-base nonvanishing on that same region, combines it with the existing sextic nonvanishing theorem, and constructs both weighted certificate records for every fitting disk. At `T_n = 7/6 - r_n + 1/512`, each disk reaches the supplied upper height `7/6`. The derivation does not call the linked Dirichlet/quadratic RH result or the Hu outer-strip theorem. Its new exports remain subject to the fresh compiler, axiom, and replay gates.

`Discriminant23FiniteClassExclusion.lean` uses the existing complete height-31 class-factor census to show that each off-critical-line sextic zero in that finite region is exactly a quadratic-base zero. It also proves that the class factor's off-line multiplicity count is zero, that the sextic and quadratic off-line multiplicity counts agree, and that their total-minus-line count excesses agree. It retains the census's required outer-strip supplier, but does not assume or invoke quadratic-base RH. It therefore isolates precisely what the finite class-factor computation contributes before the later linked-base stage.

## Height-100 connection

The existing closed theorem `discriminant23_height100_ne_zero_strip_band` supplies nonvanishing of the sextic continuation, quadratic continuation, and class fold for `0 < Re w < 1` and `(|Im w|-100)^2 ≤ 5/64`.

The existing Dottie geometry has scale `s_n=16*2^(-n)`, center `(1/2+s_n/64)+i(T-1/512)`, and radius `r_n=31*s_n/2048`. Every closed disk lies strictly in `1/2 < Re w < 1`, and `r_n≤31/128`. Therefore all depths at `T=100+1/512` fit the supplied band: `(31/128)^2=961/16384 < 1280/16384=5/64`.

The variable-center adapter preserves the explicit sufficient geometric condition `(|T-1/512-100|+r_n)^2≤5/64`. Its only additional input is geometric containment; no target nonvanishing assumption is introduced.

## Height-31 connection

The existing census theorem `discriminant23_character_line_through_thirty_one` locates every class-fold zero with `0<Re w<1` and `|Im w|≤31` on the critical line. It permits critical-line zeros.

The adapter combines that actual census with the existing closed `linked_discriminant23_base` and `discriminant23_dedekind_zero_iff_base_or_character`. A hypothetical sextic zero splits into a quadratic zero or a class zero. The linked quadratic theorem excludes the first branch strictly right of the line; the census excludes the second branch there.

Consequently every Dottie disk with `|T-1/512|+r_n≤31` obtains the exact existing weighted certificate for the sextic. The quadratic certificate is available at every height from the linked quadratic theorem, with no census-height restriction.

A closed family is supplied for every depth using `T_n=31-r_n+1/512`. Its center height is `31-r_n`; its upper edge is exactly 31. This avoids falsely treating a positive-radius disk centered at imaginary height exactly 31 as contained below the census ceiling.

## Reusable certificate objects

`DottieRationalWeightedCertificate K T n` stores a natural coefficient count `N`, rational complex coefficients `Fin N → ℚ×ℚ`, and a proof of the existing `IsDottieCompletedWeightedSampleCertificate` for the corresponding polynomial. Its methods supply `HasDottieCompletedWeightedSamples` and the existing local soundness conclusion.

The existing certificate predicate is unchanged. Its derivative allowance, Mellin-tail allowance, cutoff, and finite sample inequalities all remain required. The record is a reusable finite polynomial witness with proof, not a weaker replacement predicate.

Named objects:

- `discriminant23Height100Certificate`
- `discriminant23QuadraticHeight100Certificate`
- `discriminant23ThirtyOneCertificate`
- `discriminant23QuadraticWeightedCertificate`
- `discriminant23ThirtyOneBoundaryCertificate`
- `discriminant23LowBoundaryCertificate`
- `discriminant23QuadraticLowBoundaryCertificate`

These objects select finite rational data noncomputably using `Classical.choose` from the proved existence theorem. A successful Lean compilation certifies existence, selection, and validity. It does not evaluate a numerical coefficient table or establish bounds on coefficient count, cutoff, sample count, or runtime.

## Receipt targets

- `FieldTarget.discriminant23_height100_weighted_samples`
- `FieldTarget.discriminant23_height100_certificate_valid`
- `FieldTarget.discriminant23_thirty_one_weighted_samples`
- `FieldTarget.discriminant23_thirty_one_certificate_valid`
- `FieldTarget.discriminant23_thirty_one_boundary_weighted_samples`
- `FieldTarget.discriminant23_height100_nonzero_via_weighted_samples`
- `FieldTarget.discriminant23_thirty_one_boundary_nonzero_via_weighted_samples`

The final two theorems consume the constructed certificate through the existing soundness theorem. They demonstrate interface integration, not an independent new proof of the supplied nonvanishing region.

All modules contain full `#check @...` and `#print axioms ...` directives. Preserve actual compiler and replay output separately from these source directives.

## Remaining scope

The proposed composition connects the supplied finite regions to the existing weighted finite-sample interface; its new adapters remain unverified until the GitHub acceptance gates pass. It does not assert the all-height sextic cover or universal ERH. The first run exposed the two lemma-name errors described above and did not assess the later supplier stages. The workflow permits only the standard axiom set `propext`, `Classical.choice`, and `Quot.sound`, and writes `accepted.json` only after all required builds, type/axiom checks, and independent replays succeed.

Primary source paths are the scoped weighted modules, `lean-ideal73/DottieDyadicGeometry.lean`, the registered stable height-100 endpoint, original `DedekindDiscriminant23ThirtyOneCount.lean`, registered stable `DirectAbelianScope.lean`, and original `DedekindDiscriminant23DirichletReduction.lean`.

