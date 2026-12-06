# Dottie certificate reinforcement

## Status and source pin

These four Lean modules are proposed for GitHub compilation. They have not been compiled locally. No GitHub mutation or Action was performed in this task. The mathematical inputs were read at Extended-Riemann-Hypothesis commit `388230f992d2b49255e26b648716bc497be9a781`.

The source review found no mathematical obstruction for the supplied regions. A generic new disk interface is unnecessary: members of the existing Dottie disk family fit the proved regions, and the existing weighted completeness theorem applies to the actual continuations.

## Modules and build order

1. Compile `DedekindWeightedDottieSamples` and `DedekindWeightedDottieCompleteness` from `verification/stable-weighted-dottie-scope/source`, preserving those module names.
2. Compile `DottieReinforcementCore.lean`.
3. Compile `DottieHeight100Reinforcement.lean`.
4. Compile the census-specific dependency closure for `DedekindDiscriminant23ThirtyOneCount`, retaining registered stable owners for shared imports.
5. Compile `DottieHeight31Reinforcement.lean`.
6. Compile `DottieCertificateReinforcement.lean`.

This order allows the height-100 connection to be checked before a census-specific source-port issue could block the entire integration.

## Exact source ownership

- Root Lake `StableHeight100StripBand`, lines 2386–2391: `stable-ports/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Height100StripBand.lean`.
- Root Lake `StableDirectAbelianScope`, lines 2120–2125: `stable-ports/validation/prime-cylinder/DirectAbelianScope.lean`.
- The two weighted certificate modules deliberately have scoped owners outside root Lake. Their `verification/stable-weighted-dottie-scope/REPLAY.md` identifies the public import roots and separate object directory.
- No root Lake owner for `DedekindDiscriminant23ThirtyOneCount` was found. Its original source is under `validation/dottie-score/dedekind-mixed-theta/`. This closure needs scoped compilation or a faithful explicit port.

Use the scoped weighted modules here, not the originals with additional global zero-free imports. The scoped versions retain exactly the local certificate and completeness required for these adapters.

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

This closes a concrete composition of existing independently supplied results into the existing weighted finite-sample interface. It does not assert the all-height sextic cover or universal ERH. Any compilation failure must be diagnosed first as a scope/source-owner problem, an omitted adapter lemma, or an elaboration issue; no missing mathematical proof should be inferred from an initial failed build.

Primary source paths are the scoped weighted modules, `lean-ideal73/DottieDyadicGeometry.lean`, the registered stable height-100 endpoint, original `DedekindDiscriminant23ThirtyOneCount.lean`, registered stable `DirectAbelianScope.lean`, and original `DedekindDiscriminant23DirichletReduction.lean`.

