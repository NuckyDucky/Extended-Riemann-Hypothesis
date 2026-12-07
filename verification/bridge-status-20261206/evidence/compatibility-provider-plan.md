# Conditional compatibility-provider integration plan

Prepared on 2026-12-06 from the actual native issuers, candidate verifiers,
entry sources and retained evidence. This is a protocol review, not an
implementation or acceptance receipt. **Do not implement or issue a provider
until the relevant wrapper passes its hosted compile, exact-type/axiom audit
and independent object replay.** Later run receipts govern subsequent status.

At preparation time, Axiom's first wrapper attempt,
[run 47692679118](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47692679118),
source `ded28003f4c20f0d652016562fcd30d0e68729b6`, main job `146218657992`,
failed at the `Filter.prod` API expression. This is an elaboration error,
not rejection of the original proof. The proposed `SProd.sprod` correction
still needs hosted verification; Hu's wrapper is in preparation. See
[the exact first-attempt evidence](axiom-compatibility-first/provenance.json):
artifact `16004898628`, ZIP SHA-256
`919b87101ee7d33789c723a119f682908e4e09f114e0667c9ca709ab484f83d5`,
compiler-log SHA-256
`46d1d80262a1277ab32d92028f778e09e76e290992dbb31f0fc81e8bd109507e`.

### Later verified wrapper prerequisites

The earlier preparation snapshot is now superseded for the wrapper prerequisite:
Axiom run `47693277185`, job `146220541012`, source
`f6c9f8d6dbba397de5c0ca087de2b599fd2fdf82` verified all six compatibility
theorems, both exact native wrapper types and the independent adapter replay.
Hu run `47693540642`, job `146221360081`, source
`5ad21fe723fbc5cb68327e00e0e1deb379cc2b44` verified the actual fully quantified
iff RHS preflight, all five compatibility theorems, the exact native wrapper
type and independent adapter replay. Both receipts retain `accepted=false`,
`providerIssued=false` and `originalProviderGatesRun=false`. Their completed
wrapper gates permit the bounded provider protocol work described here; they
do not issue either original provider.

The exact retained provenance is
[Axiom](axiom-compatibility-verified/provenance.json), SHA-256
`5b9a9097656a6e81cedaf6236e1cb0bc48e62635677c49a14713aa8213a44dc6`,
and [Hu](hu-compatibility-verified/provenance.json), SHA-256
`a175269150e2f12ac8e7aac4d234f794ee823aa9ffa0c771b877ec97e8e7b9a8`.
Each directory retains its entire original diagnostics ZIP losslessly in
base64, including all raw reports and binary adapter objects. Expanded large
reports are archive-only with exact member hashes and recovery instructions.

## Why the existing issuer cannot simply be resumed

Hu's `verification/hu-native/native_gate.py::issue()` requires
`HU_NATIVE_EXACT_TYPE HuArchived.HeckeSevenEighths.heckeL_zeroFree
HeckeSevenEighths.heckeL_zeroFreeStatement`. Its original
`HeckeSevenEighthsSolution.lean` directly assigns that archived theorem to
the native statement. Axiom's `axiom_main_gate.py::transport_evidence()` and
`verify_transport()` similarly require exact native-type markers for both
archived roots before `issue()`.

Those archived-root comparisons genuinely mismatched. A checked compatibility
wrapper would establish a new theorem with the unchanged native type; it would
not make the old comparisons succeed. Never fabricate those markers, rewrite
the mismatch as a match, rename a candidate object to imply promotion, or
describe the original issuer as passed. Keep the old issuers and their failure
semantics unchanged. A distinct compatibility-provider receipt and an explicit
consumer path are required.

## Authenticated evidence to carry forward

| Input | Exact identity |
| --- | --- |
| Hu candidate origin | Source `4e7285406df51c81dd7ee9b640ee03771d2f8767`; run `47652015879`; job `146090129672` |
| Hu candidate artifact | `15995084375`; ZIP SHA-256 `47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2` |
| Hu sealed manifest | SHA-256 `7674f160790091348673335821d4997fc119e613bba55b7d0f1b6a5f6a7a41d3` |
| Hu candidate object | `HuTransportedCandidate`; SHA-256 `89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22` |
| Later Hu replay/inspection evidence | Artifact `15996084683`; ZIP SHA-256 `0463b2682e787e66d0b27cde3cb3e5ad1e7c9c760d7d0b156ff83cede903d7a0` |
| Hu independent candidate replay log | SHA-256 `80a470e078347c60cce52ecd26b06b456934eda6dbed6cd05421341910b7aa69` |
| Axiom candidate origin | Source `fcd88b3c6002cd59b7a299378faf1ec61576ee72`; run `47628758082`; artifact `15982458325` |
| Axiom candidate ZIP | SHA-256 `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370` |
| Axiom sealed manifest | SHA-256 `0e12c2ab46d905c1c7444786d7b0ebcec7680f179a05179345e339d90dfb539e` |
| Axiom candidate object | `AxiomDedekindTransportedCandidate`; SHA-256 `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d` |
| Later Axiom independent replay | Run `47644316753`; job `146065724119`; source `570d4a570abc34ec38b1d79c7d9818ec9fc4f7e7` |

Authenticate GitHub artifact/run provenance, ZIP bytes, every sealed source,
configuration and object hash, and the exact independent replay evidence.
Use the unchanged `candidate_inputs.verify_bundle()` and
`hygiene_checkpoint.py::verify()` paths. Hu's later replay continuation
manifest binds its successful replay to the same sealed candidate manifest.
Preserve the earlier checkpoint's `independentReplayCompleted=false`; attach
the later successful receipt separately rather than rewriting that snapshot.

The Hu source/export identity, full-map kernel replay, exact renamed root
type/value identity, constructor selection and completed post-replay checks
must remain authenticated. The counts remain 255,014 original declarations,
139,353 selected originals and 139,392 saved declarations. Carry the original
full-export receipt and source-guard evidence, not merely a success Boolean.
See [retained Hu evidence](hu-memory-final/provenance.json).

### Preserve the complete Hu helper and anchor scope

Require all four public helpers (`HeckeCharacter`, `IsUnramifiedAt`,
`primeValue`, `coeff` in `HeckeSevenEighths`), all three coefficient-proof
checks, and both before/after sets of these **five** auxiliary proof checks:

- `HeckeSevenEighths.HeckeCharacter._proof_1`
- `HeckeSevenEighths.primeValue._proof_1`
- `HeckeSevenEighths.coeff._proof_1`
- `HeckeSevenEighths.coeff._proof_2`
- `HeckeSevenEighths.coeff._proof_3`

Retain all **four** checked anchors:

- `NumberField.instCommRingAdeleRing`
- `NumberField.IdeleGroup.principalSubgroup`
- `IsDedekindDomain.HeightOneSpectrum.adicCompletion.instValuedWithZeroMultiplicativeInt`
- `NumberField.IdeleClassGroup.ofAdicCompletion`

The last anchor also has the separate
`HU_NATIVE_EXACT_COMPLETION_HOMOMORPHISM` exact type/value and kernel check.
The old Python issuer's minimum sets list only four auxiliaries and three
anchors; a new issuer must not regress to those minima.

Constructor evidence includes the actual `compatibleConstructors`,
`movesConstructorDependency`, `closurePass` and `closedDelta` behavior. An
incompatible family is correctly relocated and replayed; do not replace this
policy with a demand that every diagnostic `constructorsCompatible` flag be
true. Authenticate the unchanged gate source, exact selection and complete
kernel replay.

### Names-only capsule limitation

`original-witness-capsule.json` records 14 names and that exact original
`ConstantInfo` values were retained during the original process. It does not
serialize those values for reuse. It supports authenticated evidence of the
old checks, not a claim that the original checks were executed again.

A bounded continuation can carry the completed gates forward through exact
candidate/source/log hashes. Freshly executing `verifyRenamedIdentity` or
`helperAgreement` against original declarations would require restoring those
declarations; names-only metadata cannot substitute. No full transport retry
is needed for the carry-forward design.

## Minimum native entry and receipt design

### Hu

In a new isolated directory, compile an effective
`HeckeSevenEighthsSolution.lean` whose public theorem remains exactly
`HeckeSevenEighths.heckeL_zeroFree : HeckeSevenEighths.heckeL_zeroFreeStatement`,
using the checked `HuDifferentiabilityCompatibility.nativeHecke` proof. Keep
the original protected entry source intact and record both source hashes.
All number-field/character quantifiers, pole and coefficient clauses and the
`Re(s)>7/8` conclusion remain in the unchanged native statement.

The explicit provider object families are `HeckeStableChallenge`,
`HuTransportedCandidate`, `HuDifferentiabilityCompatibility`, and
`HeckeSevenEighthsSolution`, including every emitted private/server sidecar.
Do not hide the candidate behind an empty `HuTransportedProof` façade.

### Axiom

The provider families are `AxiomDedekindStableChallenge`,
`AxiomDedekindTransportedCandidate`, `AxiomDifferentiabilityCompatibility`,
`DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing`,
and `DedekindZetaZeroFree.Main`.

The quantitative public entry keeps its entire statement and uses
`AxiomDifferentiabilityCompatibility.nativeQuantitative` in its RHS/imports.
The original Main source can remain byte-identical, SHA-256
`832d4396b54bcda18eb310e8de4f9c8ff1dd2a2d8b3e328d123ea69bee7c075b`.
Both `nativeMain` and `nativeQuantitative` must separately retain their actual
archived roots, exact native-type checks and axiom checks. Delegation through
the quantitative public entry does not remove the archived Main obligation.
The all-number-field statement, coefficient clause, `Re(s)>31/32` bound and
`s ≠ 1` condition remain unchanged. The original `AuditAxiomMain.lean` can
still check the final public entry types and axiom reports.

### Carried gates versus newly executed gates

| Gate | Required treatment |
| --- | --- |
| Original export, root identities, helpers, auxiliaries, anchors, constructors and full candidate replay | Carry forward only after authenticating complete original source/object/log chains; identify the original run/job |
| Original archived-root native comparison | Retain the completed mismatch; never relabel it |
| Candidate/challenge independent replay | Authenticate exact existing object/replay receipts; do not imply a fresh replay |
| Compatibility proof | Require actual completed hosted exact-type, dependency, axiom and independent replay gates; source/object bound |
| New native public entry | Compile, check exact native type and dependency on the checked wrapper, scan axioms and independently replay its exact object |
| Provider issuance | Use a distinct deterministic compatibility-provider schema; require every foregoing gate and the complete object-family manifest |
| Downstream supplier/transfer | Explicitly validate the new schema and retain every original supplier, replay, type and axiom requirement |

The proposed receipt must name the original candidate, original mismatch,
checked compatibility theorem, canonical native entry, complete object
families, and each gate's run/job/log/hash. It must distinguish reused evidence
from new execution. An accepted wrapper alone is not an issued provider.

## Bounded implementation and downstream boundary

After wrapper acceptance, the minimum new work is an isolated entry source,
small exact-type/dependency auditor, evidence authenticator, deterministic
issuer/orchestrator, focused rejection tests and one targeted workflow. Run
the source-bound smoke before artifact downloads. Reuse authenticated completed
proof work; compile/replay only newly required entry work. Preserve failure
evidence and never issue from a partial object or incomplete gate set.

Hu's `run-transfer.sh` already exposes the provider object directory through
`LEAN_PATH`, but calls `native_gate.py::verify_transfer_inputs()`, which assumes
the old provider receipt and module set. A new consumer must explicitly
validate the compatibility schema and all four module families. This is a
necessary protocol change, not an optional check. The canonical entry keeps
the same native statement, so the downstream transfer theorem source need
not change. The actual `RayHeckeRightBand` supplier receipt, its fresh replay,
the transfer compile/replay and transfer axiom checks remain required.

### Dottie has a separate hardcoded provider consumer

The actual `verification/dottie-certificate-reinforcement/run_audit.py`
at source `faa1acd572d93b10c0a7b9883e394eb7ba0a2473`, SHA-256
`ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e`,
has an independent provider path in `Audit.prepare_hu()`. It directly runs
the original `verification/hu-native/run-native-provider.sh`, requires its
original accepted receipt, and hardcodes exactly `HeckeStableChallenge`,
`HuTransportedProof` and `HeckeSevenEighthsSolution`. It labels
`generatedOwner` as `HuTransportedProof`, checks a fresh named independent
replay for each of those families, copies their hash-checked objects, then
checks the exact public theorem type/axioms and accepts the `HuProvider`
stage. Changing only `native_gate.py::verify_transfer_inputs()` would not
make this consumer accept a compatibility provider.

A separate isolated Dottie continuation consumer is therefore required. It
must explicitly authenticate the new compatibility-provider schema and the
four actual module families (`HeckeStableChallenge`, `HuTransportedCandidate`,
`HuDifferentiabilityCompatibility`, `HeckeSevenEighthsSolution`), preserve every
source/object/type/axiom check and exact public entry replay obligation, and
record each carried original gate with its authenticated original run and
hash. Reused original/candidate replays must not be labelled fresh. Never
rename the candidate to `HuTransportedProof`, invent an old fresh-replay
marker, or change the old consumer's acceptance semantics to conceal this
layout difference. Any new receipt or stage records must name the actual
generated owner and distinguish carried evidence from new entry execution.

`Audit.run()` currently executes `Common`, `LowHeight` and `Height100` before
`prepare_hu()`, then `FiniteClass`, `Height31` and `Complete`. Preserve the
already completed earlier scoped receipts. The new consumer may enable the
Hu stage only after the distinct provider protocol passes; the outer-strip
supplier, exact downstream checks and complete-census gates remain required
before an original height-31 or complete result can be accepted. This note
does not implement that consumer or claim those later stages succeeded.

Rejection fixtures should cover altered source/object hashes, omitted fifth
auxiliary/fourth anchor, lost constructor-source guards, missing replay evidence,
changed native statements, additional axioms, unexplained object families and
attempts to present old mismatch markers as success.

The reviewed checkpoints contain sufficient authenticated evidence for this
carry-forward design. The blockers at preparation are wrapper proof/replay
acceptance and implementation of the explicit provider/consumer protocol.
The design introduces no new mathematical premise. It does not establish
unconditional ERH, a full Hecke realization, a cofinal/all-height estimate or
the complete height-31 census, and it adds no Axiom dependency to Dottie's
Hu → outer-strip supplier → complete-census path.
