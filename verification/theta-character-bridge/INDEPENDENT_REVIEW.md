# Independent review: theta navigation and verification wiring

## Review scope and result

This is a source review of the navigation validator and the proposed two-stage
GitHub verification wiring. It is not a Lean execution or a new mathematical
acceptance. No GitHub job, mutation, or local Lean process was started for this
review.

The navigation validator now rejects undeclared immutable source pins, while
retaining the distinction between a reviewed conditional theorem and an
unconditional theorem. Eight small pure-Python positive/negative cases passed.
The actual proposed map also passed in a temporary repository-shaped layout.

The CI call graph targets only the two new character modules and their real
dependencies. It does not invoke the spectral audit, a global-RH application,
or the Hu proof-provider pipeline. Its successful receipts require source
compilation, the exact requested axiom/type reports, and independent replay of
the two exact root objects. Fresh compiler acceptance remains pending.

## Navigation validator

Reviewed file: `analysis/theta-integration/check_reinforcement_map.py`.

Reviewed SHA-256 after the authorized pin correction:

```text
2040fd704a42ac2ac70e38df7897fdb26fb2bcb5e5c7de9077fd75824867704f
```

### Acceptance has the correct scope

The result field is `map_structure_accepted`. The result separately records
`kernel_verification_performed: false` and
`mathematical_statuses_promoted: false`. It preserves the submitted theorem
statuses rather than promoting `source_reviewed` or
`prepared_acceptance_pending` into a compiler verdict. A conditional theorem
may correctly be source-reviewed: neither the validator nor this review
requires its mathematical hypotheses to be eliminated.

Pinned sources receive a syntax/provenance check only. The receipt explicitly
says that their remote contents were not fetched by this check. Checkout
sources must belong to the project, exist inside the specified checkout, and
have a relative link resolving to that file; their actual bytes are hashed.
Unknown source references, unknown edge endpoints, duplicate IDs, unsupported
status/relation values, and duplicate JSON object keys are rejected.

### Defect found and corrected

The initial implementation accepted any syntactically valid 40-hex commit with
a self-consistent GitHub URL, even when that repository/commit pair was absent
from the map's declared snapshots. At the parent's explicit request, the
validator was changed to accept only:

1. The declared project snapshot pair.
2. The declared upstream snapshot pair.
3. An explicitly declared `additional_source_pins` entry, containing
   `repository`, a full immutable `commit`, and a nonempty provenance `reason`.

Duplicate snapshot/additional pin declarations are rejected. The current map
lists Grant's `grantaj/math` pin explicitly for the two-scale source rather
than allowing it implicitly. This remains a declared provenance allowlist,
not a claim that this structural check verified remote Git objects.

### Pure-Python checks performed

All temporary files were isolated and removed after the checks. No Lean source
was executed.

| Case | Expected and observed result |
|---|---|
| Valid map containing a conditional `source_reviewed` theorem | Accepted structurally |
| Self-consistent URL using an undeclared full commit | Rejected |
| Same extra pin explicitly declared with provenance reason | Accepted structurally |
| Unknown edge endpoint | Rejected |
| Unknown source reference | Rejected |
| Missing checkout source | Rejected |
| Checkout source attributed to another repository | Rejected |
| Additional pin without a reason | Rejected |

The actual map, with its two checkout-relative Lean files arranged at their
proposed repository paths, passed with 23 nodes, 25 edges, and 44 sources. Its
reviewed SHA-256 was
`2cd190214f46bae6c67985a653672757df0d8d4e952324b584a8375aed3c3535`.
The emitted receipt retained both non-acceptance flags above.

## Lean CI wiring

Reviewed files:

- `analysis/theta-integration/ci/run_audit.py`.
- `analysis/theta-integration/ci/theta-character-bridge.yml`.
- Shared implementation in
  `analysis/spectral-independence/build_and_audit.py` and
  `analysis/erh-paper/integration/run_audit.py`.
- Pinned replay driver
  `verification/stable-prime-horn-all-ranks/ReplayOne.lean` at project commit
  `388230f992d2b49255e26b648716bc497be9a781`.

### Actual execution scope

`ThetaAudit.run` calls its own setup and the shared serial stage methods. Its
setup uses `SpectralBuild.setup` for the fixed repository registry, compiler,
and Mathlib cache initialization. It does not call `SpectralBuild.run`,
`SpectralBuild.smoke`, `Audit.setup`, `Audit.run`, or `prepare_hu`. Importing
those Python modules does not execute their guarded command-line entrypoints.

There are two stages: `AbstractCharacter` with all 12 named exports, and
`Discriminant23Character` with all 9 named exports. The exact declaration
lists match the supplied sources. Four definitions are printed in full to
expose the character assumptions and constructions. The closure guard rejects
named unrelated global proof roots before compiling a stage.

The workflow uses a fixed proof-source checkout, a separate current changes
checkout, read-only repository permissions, serial Lean compilation, and
bounded runtime. Its navigation check is a preceding structural step, not an
input theorem certificate.

### Source-owner correction

The first shared resolver used `GRH/grh-compact` as the source root. The actual
pinned package configuration says `srcDir = "src"`; thus the correct character
owner is:

```text
.lake/packages/GRH/grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean
```

That mismatch would have caused owner discovery to fail. The parent corrected
the shared resolver to read the package source directory and its declared
Lean options/arguments. The theta runner now checks the exact `src/` owner,
the GRH commit, and records the package configuration and resolved arguments.
The corrected shared-helper version must be included in the proposed branch.

### Evidence and acceptance binding

The shared compiler records exact source hashes, imports, compiler arguments,
and emitted object hashes. New adapter sources are compiled with warnings as
errors. The independent axiom report requires exactly one report for every
requested declaration and rejects any axiom beyond `propext`,
`Classical.choice`, and `Quot.sound`.

`ReplayOne.lean` resolves the actual module object with `Lean.findOLean`,
compares its real path with `ERH_BATCH_OLEAN`, and calls `replayFromImports`
before printing the success marker. The stage receipt binds that marker's
raw log hash to the corresponding root-object hashes and compiled inputs.
The top-level `accepted.json` is written only after both stages, all requested
reports/replays, and the fixed-configuration check finish successfully.

### Freshness observation sent to the workflow owner

The normal workflow uses a fresh hosted runner and does not restore project
objects or old proof receipts. The shared setup also refuses an object
directory already containing `.olean` files. A standalone caller could still
reuse an evidence directory containing an older `accepted.json` or stage
receipt; an early new failure would leave that older file present. This is a
robustness concern for manual reruns, not an observed false acceptance in the
proposed fresh-runner workflow. A preflight permitting only the freshly
generated map-validation files was recommended to the workflow owner.

Similarly, source bytes are hashed, but the original branch-commit label came
from `GITHUB_SHA`; comparing it with the actual changes-checkout HEAD was
recommended as additional provenance binding. Any subsequent implementation
of these two suggestions is to be recorded below after source review.

### Final follow-up: both freshness suggestions implemented

The updated theta runner was read again after the workflow owner applied both
changes. Its constructor now refuses an evidence directory containing anything
other than `map-validation.json` and `map-validation.log`, before initializing
the proof run. Its setup reads the actual changes checkout HEAD, rejects a
disagreement with the GitHub event commit when present, and records the actual
HEAD as `auditBranchCommit`.

The shared resolver now reads the pinned compact package's `srcDir` and
recursively renders dotted TOML Lean options, preserving settings such as
`autoImplicit`, `relaxedAutoImplicit`, `maxSynthPendingDepth`, and
`pp.unicode.fun`. This resolves the identified owner-path blocker. The final
shared compiler also preserves an explicitly declared upstream `--tstack`
argument instead of appending its default and overriding that setting. It
uses `--tstack=65536` only when the selected source owner supplies none. Serial
thread/memory choices and the actual stack argument remain visible in every
build record.

The frozen theta runner strengthens freshness further: its only permitted
preexisting evidence entries must be regular map-validation files, and the
object directory must be empty. The frozen workflow explicitly enables
`set -euo pipefail` for the structural validator's `tee` pipeline, so a failed
validation cannot be hidden by successful log capture. These final changes
were inspected without executing the runner or Lean.

Final source hashes reviewed:

| File | SHA-256 |
|---|---|
| Theta runner | `bd30a924dacbb7c5e037830cda2c78658ccc34468f6dc74d14471bb0e58c2fe7` |
| Theta workflow | `e843976039eb7940d084081a7cb253bcaa7dc0abc6695800379d637945f2ac6b` |
| Corrected shared serial builder | `ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e` |

Python syntax parsing passed for the updated validator, theta runner, and
shared builder. This review found no remaining concrete wiring blocker in
those reviewed versions. No compiler or kernel result is implied.

## Separate peer mathematical source review

Reviewer: the collaborating `star_chain` agent, independent of the author of
the two new Lean modules. That reviewer read both complete source files and
reported no logical or domain overclaim. This is attributed peer source
review, with Lean compilation and kernel acceptance still pending.

The review specifically confirmed that the abstract construction retains the
anticyclotomic and cube-one hypotheses, permits the trivial character unless
nontriviality is explicitly supplied, and derives local uniformizer equality
from equality of the full Hecke characters. The concrete module preserves
the existing class character and retains `1 < w.re` for its Euler product.
Class inversion is not silently identified with conjugation of ideles, and
the outstanding adelic realization/local-compatibility adapter is not claimed
to have been completed.

The peer-reviewed Lean files remained unchanged at the frozen publication
review:

| Module | SHA-256 |
|---|---|
| `ThetaClassCharacterBridge.lean` | `e830e726533d6435b1ed496f7408f9349af7f62c36d6ad506d8b1b62bac19555` |
| `Discriminant23ThetaCharacter.lean` | `eb8fafb5ab97cdfe92f0bca46f5bf64c330b723dc0d88dbd2d292e6055cc8eae` |

## Interpretation

### Final assembled navigation check

The parent reran the structural validator on the assembled publication paths after the map's final spacing and finite-idele wording updates. It passed for 23 nodes, 25 edges and 44 source references; final map SHA-256: `4c1215371b84d708a20dd96feeecd803a6cb7a9600a59eb74d363f6ae486ee66`. The receipt still records no kernel verification and no promotion of mathematical status. The root Lake configuration was also parsed to confirm the explicit `ThetaCharacterBridge` library resolves to the same two adapter files used by the audit. No local Lean command was run.

A future passing Lean receipt will certify the exact printed theorems,
including their explicit character assumptions and the Euler-product domain
`1 < w.re`. It will not construct an unmentioned adelic realization of the
discriminant-23 class character, supply a missing prime bound, or establish
another RH conclusion. The navigation map retains those separate steps.


## Subsequent execution evidence — December 6, 2026

The source review above records the state before the first execution. GitHub run `47620596036`, job `145990591958`, subsequently accepted `AbstractCharacter` at commit `1fb0057206383cd84297a98b2cd80655ae3023f1`. The original [stage receipt](receipts/run-47620596036/stage-acceptance/AbstractCharacter.json) and its [preservation provenance](receipts/run-47620596036/provenance.json) are copied from artifact `15977922421`. The artifact ZIP SHA-256 was checked against GitHub metadata; source, root-object, definition-log and replay-log hashes were verified before preserving the selected entries byte-for-byte.

The run's manifest lists only `AbstractCharacter` as completed and records a timeout during the concrete stage. It contains 850 completed source-module records. No concrete-stage acceptance is inferred from those records. The map's single status promotion concerns the generic cubic adapter; its existing anticyclotomic/cubic premises are unchanged. No Lean execution was performed locally to preserve this evidence.


## Resumable verification hygiene review

The [checkpoint and workflow review](HYGIENE_REVIEW.md) records the subsequent split into independent abstract/concrete jobs and the exact dependency-reuse gates. Twelve pure-Python integrity tests passed. The actual historical ZIP passed all 2,508 recorded object hashes; a complete offline recorded-plan fixture restored 849 library modules and 4,165 object/IR files. This fixture validates the archive layout, flags and payload bytes; it does not substitute for the current-source byte comparisons performed in GitHub. No new adapter object or old target acceptance receipt is restored.

The source of both mathematical adapters remains unchanged from the recorded abstract-stage result. Fresh acceptance of the concrete stage still requires the new GitHub execution.
