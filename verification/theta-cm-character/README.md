# Discriminant-23 CM and Hecke-character continuation

**Status: source prepared; no compiler or kernel acceptance has been issued.**
This isolated stage contains 11 declarations. It adds the missing CM-field
realization for the project's actual `discriminant23QuadraticSubfield`, then
packages the prepared continuous character as the pinned upstream `HeckeChar`.
The earlier topological character is itself awaiting the active clean campaign.
No artifact from that campaign is consumed by this source preparation.

The following [conjugation/anticyclotomic stages](../theta-conjugation-character/README.md)
now implement the next arithmetic connection as separately reviewed source.
They preserve this module's bytes and its 11 declarations, bringing the full
theta lane to 87 targets and seven root replays. The source-review plan below
records how that continuation was derived; its implementation and hosted
verification contract are documented in the new stage.

## Mathematical step

The original `discriminant23QuadraticSubfield_finrank` proves that this field
has degree two over `ℚ`. The original
`discriminant23_quadratic_totallyComplex` proves total complexity for the same
field. Pinned Mathlib's `NumberField.IsCMField.ofCMExtension ℚ F23` combines
those results with the existing number-field structure and the total reality
of `ℚ`. This proves `discriminant23Quadratic_isCMField`; it does not take a CM
structure or any target identity as an extra hypothesis.

`discriminant23CMType` retains the existing `NumberField` and `PlaceEmbedding`
instances, then supplies that proved CM-field property. Its instance attribute
is local to this module. A later caller can use
`letI := FieldTarget.discriminant23CMType` when working with this realization.
Keeping the original embedding choice makes the earlier `toAdele.range`
rational-point condition definitionally compatible with upstream `HeckeChar`.

`discriminant23HeckeChar` uses the exact continuous full-idele character and
its proved rational-triviality condition. The remaining identities verify the
entire finite part, the cube relation, weight zero, unramifiedness at every
finite place, the original prime coefficient, and the original Euler product.
The Euler-product hypothesis remains `1 < w.re`.

## Exact source dependencies

| Role | Pinned source |
| --- | --- |
| Original degree-two theorem | [DedekindDiscriminant23Quadratic.lean at 388230f](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Quadratic.lean) |
| Original total-complexity theorem | [DedekindDiscriminant23Integers.lean at 388230f](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Integers.lean) |
| Prepared continuous/rational-trivial character | [Discriminant23TopologicalCharacter.lean at f6d3020](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/f6d3020f35cf0f113dededb339e1f7e68dcbea18/verification/theta-topological-character/source/Discriminant23TopologicalCharacter.lean) |
| CM-field construction | [Mathlib CMField.lean at 56a0058](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/NumberField/CMField.lean) |
| Original CMType and embedding choices | [GRH CoprimeValuation.lean at 72fead1](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/CoprimeValuation.lean) |
| Exact Hecke-character interface | [GRH CharacterDefs.lean at 72fead1](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean) |

`stage.json` lists every new target and hashes six unchanged original/adapter
inputs. The three older character sources retain their previously reviewed
bytes. The Lean compiler pin remains
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

## Independent hosted validation

This source-prepared addition does not alter any running workflow. The future
`verification/theta-topological-character/run_fresh.py` now integrates it as
the fifth stage. Through this stage, the ordered inventory contains the unchanged
previous 58 targets plus these 11 targets. The two following conjugation/character
stages bring the complete inventory to 87 targets and seven independent exact-root
replays. The common workflow preflight runs the eight CM source-guard fixtures and checks
the two original arithmetic files from the separate `audited` checkout.

For that new hosted integration lane:

1. Check out original theorem sources at `388230f`, the exact protected adapter
   sources listed in the manifest, and this new module from its reviewed
   control commit. Run `source_guard.py` against those separate source owners.
2. Build a new same-run foundation from the pinned Mathlib and support-package
   sources with caches disabled. Authenticate its receipt with the common
   `verify_fresh_environment` gate; begin with empty project/GRH object roots.
   Do not download or relabel objects from active run `47726225013`.
3. Rebuild the entire selected dependency closure through all four preceding
   theta stages, this fifth stage and the two following conjugation/character
   stages. Audit these 11 declarations, the previous 58 targets and the 18
   following targets; print all required construction definitions. Restrict
   axiom dependencies to `propext`, `Classical.choice`, and `Quot.sound`.
4. Independently replay the newly emitted `Discriminant23CMHeckeCharacter`
   module in a fresh process using exact object resolution. Preserve the
   original source, complete object-family, and final hash gates. Acceptance
   must be bound to this new run and source commit.

The common foundation verifier, `FullRebuildAudit.lean`, registered-module
census, and campaign report gates are unchanged by this integration. All three
theta source-boundary reports are retained and hashed; the final theta receipt
requires the exact seven-stage target map, all 87 axiom-report keys, and seven
ordered replay roots. It revalidates all three source boundaries before writing
`accepted-full-clean-theta.json`.

Local checks are limited to Python source-boundary validation. The eight
focused fixtures check changed/missing inputs, incomplete target coverage,
new global assumptions, symlinked source paths, artifact-reuse policy, and
false source-only acceptance claims. They do not execute Lean.

## Remaining arithmetic boundary

The required next identity is that actual field conjugation induces inverse
ideal classes. It will imply the anticyclotomic condition for this concrete
Hecke character, enabling the existing cubic `AutChar.baseChange` recovery
theorem. Neither that identity nor the later quantitative theta estimates is
assumed or claimed by this stage.

### A smaller concrete route identified by source review

The next arithmetic obligation can start with the existing integral generator
`discriminant23Omega`: prove that actual CM conjugation sends `ω` to `1 - ω`.
The original [integer-ring source](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Integers.lean)
already supplies `discriminant23Omega_sq` and
`discriminant23Integers_coordinates`. Pinned Mathlib's
`IsCMField.complexEmbedding_complexConj` and
`IsCMField.coe_ringOfIntegersComplexConj` connect the actual automorphism to
complex conjugation after an embedding.

The [norm-form source](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23NormForms.lean)
defines `discriminant23NormTwoIdeal` by the residue condition `ω = 0` modulo
two. The [class-number source](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ClassNumber.lean)
defines `discriminant23NormTwoConjugateIdeal` using `ω = 1` modulo two, proves
`discriminant23_normTwoConjugate_class`, and proves
`discriminant23_class_candidates`: every class is the identity, the first
norm-two class, or its inverse. The name of the second ideal alone does not
establish its relation to actual CM conjugation.

The bounded next chain is therefore:

1. Prove the generator formula `σ(ω) = 1 - ω` for the actual CM conjugation.
2. Use integer coordinates and `discriminant23ResidueHom_apply` to prove that
   `σ` maps the residue-zero norm-two ideal to the residue-one ideal.
3. Use `ClassGroup.mulEquiv` and `ClassGroup.mulEquiv_mk0` from pinned Mathlib's
   [ExtendedHom.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/ClassGroup/ExtendedHom.lean),
   then the three class candidates, to prove inversion on every ideal class.

The finite-idele continuation has an existing local interface. In pinned GRH,
`mem_star_place` identifies the conjugate prime,
`star_locIdele` identifies conjugation of a local idele, and `v_conjLoc`
preserves its valuation. The unramified local-power identity and the closed
subgroup criterion `mem_of_locIdele_mem` then provide a route from inverse
prime-character values to the anticyclotomic identity on all finite ideles.
This route keeps the chosen divisor map and the existing character unchanged.

The relevant upstream files are
[CoprimeValuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/CoprimeValuation.lean),
[ArtinDefs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/Groups/ArtinDefs.lean),
[HeckeContinuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeL/HeckeContinuation.lean),
and [EulerProduct.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeL/EulerProduct.lean).
Conjugated uniformizers need not equal the chosen uniformizers, so the next
proof must use valuation preservation and unramifiedness. The local-power
lemma lives in a broader analytic module; its import versus a small local
helper should be assessed explicitly when implementing the next stage.

This section records a source-review plan. No conjugation or anticyclotomic
declaration has been added to the 11-target stage or accepted by these checks.
