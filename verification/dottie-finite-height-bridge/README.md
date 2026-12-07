# Finite-height Dottie bridge

This job checks the reusable connection between complete class-factor counts and
the existing rational weighted Dottie certificate interface. Its analytic inputs
are explicit. The existing unconditional height-31 integration and its Hu provider
requirements remain unchanged.

## What is already accepted

[Run 47617111445](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47617111445)
accepted the Common, LowHeight and Height100 stages: 41 declaration audits and four
independent root replays. It then failed in the older Hu projection transport before
FiniteClass, Height31 or Complete. The latter three stages did not execute.

The full height-31 census genuinely needs the outer-strip nonvanishing supplier:
`DedekindDiscriminant23ThirtyOneCount` reaches
`DedekindDiscriminant23SevenEighths` and `DedekindSevenEighthsCoverage`.
Reordering the remaining stages cannot remove this dependency.

## The independent bridge

`DottieFiniteHeightBridge.lean` imports the checked Dottie certificate core, the
actual discriminant-23 factorization, and the finite-strip multiplicity-count
definitions. It does not import the Hu provider or the height-31 census.

The two inputs are finite-height nonvanishing of the actual quadratic continuation
and location of the actual class-character zeros on the critical line. The latter
can be obtained from equality of the complete count and the critical-line count
for an entire function explicitly identified with `discriminant23CharacterFold`.
Factorization then gives finite-height sextic nonvanishing. The existing geometric
disk bound and rational approximation theorem produce finite rational certificate
data, which passes through the existing weighted-certificate soundness theorem.

The new job freshly compiles this module, prints exact types and axioms for all ten
public declarations, and independently replays its exact emitted object. It only
writes `accepted-conditional-bridge.json` after these checks pass. Such a receipt
does not supply the input at height 31 or accept the full original integration.

`DottieHeight31BridgeIntegration.lean` is the prepared supplier connection: it uses
the actual complete count at 31 and the already linked quadratic result, then
feeds them to the new bridge. It is **not selected by this independent job**. Its
fresh compilation and replay remain blocked by the Hu-dependent count supplier.

## Completed dependencies are reused with authentication

The job pins archive 15981995440 from the failed run above, at source
`f8ae4cd572e3d82591fd401023fb642fac98715c`:

- ZIP SHA-256: `8a87764d656c1729a22cc1591f5254b741ea368d1f32c702467d4fde507fe24a`.
- Original theorem-source checkout: `388230f992d2b49255e26b648716bc497be9a781`.
- Lean commit: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Before reuse, the job checks GitHub artifact/run/repository identity, the fixed ZIP
digest, completed-record and environment manifest digests, current source bytes,
imports, semantic compiler options, object hashes and project dependency closure.
The old record format did not individually hash IR sidecars; their bytes are bound
by the authenticated whole-archive digest, and their individual hashes are recorded
in the new restoration report. Only sidecars of eligible completed modules are
restored. Unrecorded objects, including incomplete provider objects, are excluded.

Old acceptance receipts are not used to accept the new target, and no new bridge
object is restored. The job refuses a large rebuild if the expected continuation
cannot be recovered. It preserves authenticated input bytes and all new diagnostic
artifacts for 30 days. It does not invoke the old failing Hu transport.

## Preparation and execution status

Preparation uses static source checks and Python authentication/restoration tests.
No local Lean execution is performed. The original conditional bridge result and
the current shared-driver integration have separate verification records. The
supplier integration is a separate entry in `bridge-map.json`.

## Previously accepted conditional bridge

[Run 47644625153](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644625153)
passed at commit `b3aea1e25d4c18ac8e3b58f6c3ccc9d0488727bf`. It restored
1,032 authenticated dependency modules, freshly compiled `DedekindFiniteStripCounts`
and `DottieFiniteHeightBridge`, audited the ten requested declarations, and
independently replayed the exact bridge object. All ten axiom reports contained
only `propext`, `Classical.choice`, and `Quot.sound`.

The evidence artifact is `15986065532`, with SHA-256
`366fa1b875cc12110cbe96203923c89d42934a26728a04d8718c6cce0ee9a454`.
Its receipt explicitly records `conditionalBridgeOnly: true`,
`height31InputsSupplied: false`, and
`originalUnconditionalIntegrationAccepted: false`. This was a dependency-reusing
conditional check; it did not accept the complete fresh rebuild. The two Lean
source files remain unchanged in the current-driver update below.

## Current reinforcement driver integration

The original conditional bridge run used reinforcement driver SHA-256
`d507966a12dbb47780791047ceaae21f8f68897754ca86e662aba9e255906db2`.
The shared driver on the integrated main branch has since changed. The earlier
bridge result does not verify this integration.

This update continues to load
`verification/dottie-certificate-reinforcement/run_audit.py` from the current
`--changes` checkout and authenticates its current SHA-256
`ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e`.
There is no archived-driver fallback.

The reviewed driver update reads the pinned GRH package's source directory,
Lean options, and additional arguments from its lakefile and honors an explicit
`--tstack` argument. The bridge's cache-option comparison now matches that
current compilation behavior. Records whose semantic arguments differ remain
ineligible for reuse; the existing dependency-closure and bounded-rebuild
checks remain active.

The source pins, conditional target scope, exact checkpoint identity and schema
checks, proof sources, and replay gates remain unchanged. The manifest records
the actual shared driver path and digest. Python checks verify loader identity,
the current compiler-option behavior, source resolution, and rejection of
incompatible cache records. The updated integrated checkout passed a new hosted run of
`dottie-finite-height-bridge.yml`, including fresh auditing of all ten targets and
independent replay of `DottieFiniteHeightBridge`, as recorded below.

## Accepted current-driver result

[Run 47744736885](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47744736885)
passed at `071681028b04c03183464490ec1c10586a605819`. All 21 Python controls
passed. The job restored 1,032 authenticated dependency modules, freshly compiled
`DedekindFiniteStripCounts` and `DottieFiniteHeightBridge`, audited the ten exact
targets, and independently replayed the freshly emitted bridge object. Every
axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.
The two compilations, audit and replay each recorded exit status zero.

The [exact acceptance receipt](evidence/run-47744736885/accepted-conditional-bridge.json),
[review summary](evidence/run-47744736885/review-summary.json), and
[exact replay log](evidence/run-47744736885/replay-DottieFiniteHeightBridge.log)
retain the tested commit, current shared-driver identity, target inventory,
source/object hashes and scope. The full
[hosted evidence artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47744736885/artifacts/16027366952)
is 780,082 bytes and was authenticated against SHA-256
`a1b72b2dc86d9c40056ae586ffe5231ab2368cbf4a842c44c075fc8571c86740`.
The retained receipt binds the larger stage report by SHA-256; that stage report
and the remaining compilation evidence are in the full artifact.

The manifest and receipt record the actual current shared driver at its original
path with `currentSharedDriverUsed: true`. The root object matches the receipt,
nested stage report and build record; its exact replay marker and log digest
agree. [Archive integrity](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47744743379)
also passed at the tested head.

This accepts the current-driver integration for the ten-target conditional scope.
Both receipts retain `conditionalBridgeOnly: true`,
`height31InputsSupplied: false`, and
`originalUnconditionalIntegrationAccepted: false`. The prepared height-31
instantiation remains unselected in this job. The separate fresh-source campaigns
in [PR187](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/187) and
[PR190](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/190) keep their
own source revisions, dependency policies and pending mathematical verdicts.
