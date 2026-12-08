# Discriminant-23 topological character

This continuation proves the topological step for the actual finite-idele
character constructed in the accepted theta bridge. The new Lean source and
24-target audit manifest are prepared for a **full clean hosted source build**.
No local Lean execution has been performed and no theorem receipt is issued by
source preparation.

## Mathematical step

The accepted divisor map was chosen from `exists_idele_divisor_hom` with its full
specification. That specification identifies its kernel with `idelesUnitOff ∅`.
Upstream proves this integral-ideles subgroup is open. Composing the divisor
with the actual ideal-class character places that open subgroup in the
character kernel. The new file derives openness of the character kernel,
local constancy, and continuity from these existing mathematical facts.

The same proof also gives unramifiedness at **every** finite place. Combined
with the already proved principal-idele identity, the units-valued character
satisfies upstream's exact `IsHeckeOfType` predicate at weight zero. Its
`heckeCoeff` value at each prime is the project's original
`discriminant23ClassWeight 1` coefficient. The existing Euler product retains
its domain `1 < w.re`.

The full-idele extension composes the continuous finite character with the
finite projection of upstream's exact product `𝔸 F23`. It is continuous,
trivial on principal ideles and on all rational points in that product, and
agrees with the original character on finite ideles and every local
uniformizer. Its cube is one.

No continuity hypothesis is introduced. All character and divisor values are
those of the existing discriminant-23 construction.

## Remaining connection

The CM-specific upstream `HeckeChar` type requires a `CMType` realization of
the actual quadratic field. Applying the accepted cubic theta adapter also
requires proving that actual field conjugation induces class inversion, hence
the character's anticyclotomic identity. This topological source does not
assume or assert those facts. The separate
[`theta-cm-character`](../theta-cm-character/README.md) fifth stage now prepares
the actual CM realization and upstream `HeckeChar`, preserving this source
and all its existing statements. Conjugation/class inversion and the resulting
anticyclotomic identity are now prepared in the separate
[`theta-conjugation-character`](../theta-conjugation-character/README.md)
sixth and seventh stages. They retain the original objects and supply the
concrete class inversion, anticyclotomic identity and exact base-change
recovery. Their hosted validation is pending. Matching the resulting theta
estimates to the sextic remainder remains a later quantitative step.

## Source and audit interface

The existing three adapter files and theta/Dottie audit implementations are
preserved with their exact SHA-256 and Git blob identities from
`baa7784727ebf8c3e2560d4d04a4349331ef53f8`. The shared spectral setup helper is
pinned separately to its existing main version at
`861e578f6a6584245425b1e1c5578b3846d94d8d`. Its reviewed difference is an optional
constructor check for a prerequisite auditor-source hash, plus that option's
standalone CLI flag. Theta does not supply the option. Its inherited source
owner, compiler, type/axiom and replay methods are unchanged; the continuation
never invokes the helper's historical cache setup. The exact old and reviewed
helper hashes and source commits are recorded in `stage.json`.

Existing receipts remain historical evidence for their named declarations.
They cannot accept the new source.

`stage.json` supplies the common rebuild runner with:

- The exact new source owner and its required three existing adapter owners.
- All 24 definitions/theorems for fresh type and transitive axiom reports.
- All four new construction definitions to print in full.
- The exact root object to replay independently.
- The allowed axiom set `propext`, `Classical.choice`, and `Quot.sound`.
- A full clean source-closure build policy, including Mathlib source
  dependencies, with no accepted project-object checkpoint restoration.

`run_fresh.py` checks all three previous stages again, then this topological
stage, CM/Hecke stage, class-conjugation stage and actual anticyclotomic/base-change
stage: **87 named targets and seven independent root replays**. The preceding
69 targets and five source files are unchanged. All three continuation source
guards run against their exact source owners. The new guard additionally
protects the original integer/residue/class-number sources. The final receipt
requires the exact seven roots and all 87 named axiom reports, and all three
source boundaries are rechecked after the inherited stage gates.
Its explicit setup
verifies the current workflow's freshly source-built foundation through
`verification/full-rebuild/environment.py`; it never calls the original
cache-fetching setup or checkpoint restorer. GRH and project source modules
compile into an empty per-job object directory. Only the pinned compiler
distribution and the foundation produced by this same workflow execution are
inherited.

The runner accepts `--fresh-environment` and `--dependency-objects` together
with `--repo`, `--changes`, `--evidence`, and `--objects`. Its internal budget is
320 minutes with a 15-minute final-verification reserve. The common workflow
should allow 335 minutes for this command and 360 minutes for the job, retaining
raw logs and completed stage receipts on failure. These are resource ceilings,
not completion estimates. The new receipt is
`accepted-full-clean-theta.json`; it is written only after every compiler,
axiom and independent-root check has passed. The source-only stage manifests
remain marked as awaiting hosted compiler and independent replay; extending
the runner does not itself establish acceptance of the new Lean sources.

The existing mathematical source pin is
`388230f992d2b49255e26b648716bc497be9a781`, with Lean 4.35.0 commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and compact GRH source
`72fead102f663d5c7a407964a13dc0cf9d977207`.

`source_guard.py` checks the unchanged accepted sources, the exact new target
inventory, narrow imports, construction inventory, and full-rebuild policy.
Its report explicitly records that it performs no kernel verification and
issues no theorem acceptance. The hosted runner must separately compile the
complete selected dependency graph, check every exact type/axiom report, and
independently replay the emitted root before acceptance.

Seven source-boundary rejection tests pass locally. They reject changed prior
adapters/checkers, missing declaration targets, a weakened axiom allowlist,
checkpoint reuse, and an unrelated new proof import. These Python checks do
not establish that the prepared Lean proofs compile.

Twelve integration fixtures check the seven-stage inventory, unchanged
inherited proof gates, exact source ownership, missing seventh replays,
old five-stage receipts, substituted axiom-report names, and changes to any of
the three source boundaries before final acceptance. Together with the seven
topological source-guard fixtures, eight CM fixtures and 24 conjugation guard
fixtures, the three theta suites contain 51 passing Python checks. Their
receipt fixtures mock the compiler/replay run; they do not execute Lean or
issue mathematical acceptance.
