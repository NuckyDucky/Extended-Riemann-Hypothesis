# Actual discriminant-23 conjugation and Hecke base change

**Status: source prepared and independently reviewed; hosted compilation,
axiom audits and kernel replay are pending.** This continuation appends two
modules, containing 18 public declarations, to the five preceding theta stages.
The full theta lane now requires **87 named targets and seven exact-root
replays**. Every preceding mathematical source and all 69 prior targets remain
unchanged.

## Arithmetic connection

`Discriminant23ClassConjugation.lean` uses the actual CM structure from the
preceding stage. Its six targets establish the following chain in the prepared
source:

1. Actual CM conjugation sends the existing integral generator to `1 - ω`.
   The argument uses the original relation `ω² = ω - 6`. In any complex
   embedding, the imaginary part is nonzero and the real part is one half.
2. Conjugation exchanges the original norm-two ideals defined by `ω = 0` and
   `ω = 1` modulo two. The proof uses the original integer coordinates and
   residue homomorphisms.
3. The induced `ClassGroup.mulEquiv` acts by inversion on the distinguished
   norm-two class and then on every class, using the original exhaustive
   three-class description.
4. The result is expressed for the exact conjugate finite-prime fractional
   ideals used by the existing character.

The proof does not assume the desired conjugation or class-inversion result.
The source defines one new public construction,
`FieldTarget.discriminant23ClassGroupConjugation`; the original field,
generator, ideals, class group and CM-type choice are retained.

## Character connection

`Discriminant23AnticyclotomicCharacter.lean` consumes the exact arithmetic
result. Its 12 public declarations carry it through the existing character:

- Conjugate prime classes yield inverse values at the chosen uniformizers.
- Unramifiedness and preservation of local valuation extend the identity to
  every local idele. Conjugated uniformizers are not assumed to equal the
  independently chosen uniformizers at the conjugate places.
- Continuity and the existing closed-subgroup/local-idele criterion extend
  the identity to every finite idele.
- The existing full-to-finite projection commutes with conjugation, giving
  the actual full character's anticyclotomic identity.
- The existing cubic construction defines `FieldTarget.discriminant23AutChar`.
  Its upstream base change recovers `discriminant23HeckeChar`, including the
  exact original finite part and every original prime coefficient.
- The original Euler product is restated through that base change, retaining
  precisely the hypothesis `1 < w.re`.

The elementary local-valuation argument is a private helper. It uses the
existing imports and avoids adding the broader analytic continuation module
merely to obtain that local calculation. The chosen divisor map and all prior
character definitions remain unchanged.

## Exact source authorities

| Input | Pinned authority |
| --- | --- |
| Original field, integers, residue ideals and class-number calculation | Project commit `388230f992d2b49255e26b648716bc497be9a781` |
| Three original character adapters | Exact protected source bytes from `baa7784727ebf8c3e2560d4d04a4349331ef53f8` |
| Topological character | Exact protected source bytes from `f6d3020f35cf0f113dededb339e1f7e68dcbea18` |
| Actual CM/Hecke adapter | Exact protected source bytes from `d6285aff5bc388af72e4c495f089c744bb492544` |
| Lean 4.35.0 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Compact GRH source | `72fead102f663d5c7a407964a13dc0cf9d977207` |

The original arithmetic files are
[Quadratic](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Quadratic.lean),
[Integers](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Integers.lean),
[NormForms](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23NormForms.lean),
and [ClassNumber](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ClassNumber.lean).
The upstream interfaces are pinned Mathlib's
[CMField](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/NumberField/CMField.lean)
and [ClassGroup.ExtendedHom](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/ClassGroup/ExtendedHom.lean),
and compact GRH's
[CoprimeValuation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/CoprimeValuation.lean),
[ArtinDefs](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/Groups/ArtinDefs.lean),
and [EulerProduct](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeL/EulerProduct.lean).

## Verification contract

`stage.json` enumerates all 18 public declarations, the two public definitions
to print, both exact source owners, and the two new roots to replay. It binds
nine unchanged original/adapter input files and both new Lean files by SHA-256,
Git blob identity and byte count.

`source_guard.py` verifies those boundaries and the original source/compiler
pins. It rejects changed or missing inputs, escaped or symlinked paths,
incomplete declaration/construction inventories, new assumptions or proof
admissions, weakened axiom/rebuild policies, and source-only acceptance claims.
The reviewed import lists are fixed independently of the editable manifest;
unsupported import syntax is rejected instead of ignored. Same-line attributes
cannot hide a private axiom or an omitted public target.

The common fresh runner rebuilds the complete selected project/GRH source
closure against a newly built Mathlib/support foundation from its own run and
attempt. It requires all seven ordered roots, all 87 named axiom-report keys,
and all original compiler/type/replay gates. The only allowed axioms remain
`propext`, `Classical.choice`, and `Quot.sound`. It retains, hashes and rechecks
all three continuation source-boundary reports before final acceptance.

The original full campaign at `f32927e` keeps its own identity and scope.
This expanded campaign must have its own source commit, fresh foundation and
receipts; it does not consume or relabel the original campaign's objects.
All Lean work runs in GitHub Actions.

## Preparation evidence and next boundary

- 24 focused tests of the new source guard passed, including the two import
  and attributed-axiom regressions found in independent review.
- The updated topological/integration suite passed 19 tests; the unchanged CM
  guard suite passed eight. The three theta suites therefore passed 51 tests.
- The three source guards passed against their actual pinned inputs. The
  fresh runner's import/CLI and workflow YAML/shell checks passed.
- Independent mathematical review checked the six arithmetic and 12 character
  declarations against the pinned APIs. No new desired-identity hypothesis is
  introduced. This review is separate from hosted Lean acceptance.

The remaining mathematical work after these source connections is the
quantitative theta estimate and its matching to the sextic remainder. This
continuation does not claim those estimates or an additional zero-location
conclusion. Hosted results determine whether the prepared sources pass the
declared compiler, axiom and independent-replay gates.
