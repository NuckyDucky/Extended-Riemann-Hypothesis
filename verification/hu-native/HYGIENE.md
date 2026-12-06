# Hu native transport: constructor layout, helper proofs, and diagnostic scope

This hygiene change repairs a specific native-environment selection defect exposed by
[run 47407847312](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47407847312).
It does not replace the original proof, change its theorem statement, or issue a native
provider on the strength of a diagnostic report.

## Recorded failure

The original Hecke proof export is already covered by a separate successful stable-kernel
replay. Its identity and original source/dependency pins are recorded in
[`verification/stable-hecke/export-receipt.json`](../stable-hecke/export-receipt.json)
and the adjacent accepted-export and stable-kernel receipts.

The failed native run passed the helper-definition, coefficient-proof, instance-anchor,
and completion-homomorphism checks. Its later kernel replay rejected
`HuArchived.MulEquivClass.map_mul`: the term projected a `MulHomClass F A B`, while its
archived type required the multiplicativity equation for every `f`, `a`, and `b`.
The run did not save or issue an accepted native provider.

The two pinned Mathlib definitions explain the mismatch:

- [Original Mathlib 0493595e](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/Algebra/Group/Equiv/Defs.lean)
  defines `MulEquivClass` with a direct `map_mul` field.
- [Stable Mathlib 56a00585](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Equiv/Defs.lean)
  defines it by extending `MulHomClass`.

The outer class type, constructor name, and number of fields alone cannot establish that
the type at a projection index is unchanged.

## Repair

`HuNativeReplay.lean` now checks every constructor type before reusing a native inductive
family. It also rechecks whether a constructor type depends on a relocated declaration
on each closure pass, and traverses the signatures of reused declarations so relocation
can propagate to their consumers.

An incompatible family is transported under the existing `HuArchived` namespace with
its original constructor/recursor information. No projection is replaced by a different
mathematical assertion. The original proof terms still have to pass the kernel.

These guards follow the existing constructor-family safeguards in
`verification/axiom-main-native/AxiomMainNativeReplay.lean`. This targeted repair can
expose another downstream disagreement. Successful native theorem acceptance remains
an execution result to obtain, rather than a conclusion of this source change.

## Follow-up: exact helper auxiliary proofs

[Run 47629735642](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629735642),
at source `b6c6298f430df9e84eb0e2cfae4bd6d40de00ccd`, passed the existing helper,
coefficient-proof, and instance-anchor checks, then stopped during closure selection:

```text
HU_NATIVE_CLOSURE pass=1 selected=122048 relocated=122088
uncaught exception: Helper HeckeSevenEighths.HeckeCharacter would require relocation. Changed direct dependencies: #[HeckeSevenEighths.HeckeCharacter._proof_1]
```

The signature traversal reached the generated theorem
`HeckeSevenEighths.HeckeCharacter._proof_1`. The previous native-owner filter allowed
the four public helpers and three coefficient auxiliaries but omitted this generated
helper theorem. That forced relocation of the auxiliary, after which closure selection
correctly refused to relocate the fixed public helper. This is the observed new stop;
the run did not reach the kernel replay that previously rejected the projection.

The follow-up discovers only direct `_proof_*` children of the four exact public helper
names. Each must be a theorem in both environments, retain the stable
`HeckeStableChallenge` owner, remain unrelocated, and have exactly equal universe
parameters, type expressions, and proof expressions after the permitted renaming.
These checks run before closure selection and again after kernel replay. The original
coefficient checks remain present; their universe-parameter comparison is also exact.
Only these checked helper auxiliaries become eligible for native reuse. A missing
declaration, changed body, changed type, wrong owner, wrong kind, or moved auxiliary
still fails the run. The actual original/native equalities remain checks for the next
GitHub execution, not a result asserted by this repair.

Provider issuance additionally requires helper-proof agreement markers before and after
both the interface and full proof replays, with the same discovered set in both logs.
It requires the already identified `HeckeCharacter._proof_1` and three coefficient
proofs and rejects names outside the four exact helper scopes.

The authenticated failed-run evidence is artifact `15980602599`, ZIP SHA-256
`557f3fe38919116491a77593b053bc81f096266aa6fbd3269a20d727788989e3`.
Its transport measurement records 41:01.71 elapsed, peak RSS 12,297,616 KiB, and exit 1.
The recorded failure was the closure exception above, not an out-of-memory or timeout
termination. No accepted native provider was issued. The constructor-layout repair
still requires execution through the old rejection point and all subsequent gates.

## Execution order and acceptance

The isolated hygiene workflow first runs the small driver check:

```bash
lean -j1 --run verification/hu-native/HuNativeReplay.lean smoke
```

The expected marker is `HU_NATIVE_DRIVER_OK`. This checks that the driver elaborates and
its entry point runs on the selected runtime; it is not a replay of the Hecke proof.
The check runs before downloading the preserved full proof export.

The subsequent run authenticates the preserved original input ZIPs, builds and
independently replays the unchanged stable challenge, checks the original public helper
definitions and instance anchors, and transports the selected proof closure.

The existing acceptance chain remains in force:

1. Kernel replay of the transported declarations.
2. Revalidation of the exact original helpers and instance anchors.
3. Equality of the renamed theorem's type and proof value with the original renamed
   declaration, followed by `Kernel.isDefEqGuarded` against the unchanged
   `HeckeSevenEighths.heckeL_zeroFreeStatement`.
4. The standard-axiom check and saving of `HuTransportedProof.olean`.
5. Separate named kernel replay of that object and of `HeckeSevenEighthsSolution`.
6. `native_gate.py issue`, which checks the exact source, theorem/anchor/helper markers,
   axiom reports, and independent replay markers before writing
   `native-proof-receipt.json` with `accepted: true`.

The existing helper, anchor, target, axiom, and provider requirements remain in force;
the follow-up adds exact helper-auxiliary checks and receipt evidence. The hygiene
workflow uses its own trigger and concurrency group so it does not restart the
AxiomMain work.

## Diagnostic files

Setting `HU_NATIVE_DIAGNOSTICS` to a writable directory enables these reports:

| File | Meaning |
| --- | --- |
| `constructor-layout-before.json` | Original and native `MulEquivClass`/`AddEquivClass` families before closure selection. |
| `constructor-layout-selected.json` | The same declarations after closure selection, with selected/relocated flags and original, native, and renamed types. |
| `helper-proofs-interface-before.json`, `helper-proofs-interface-after.json` | Exact original, native, and renamed helper-auxiliary expressions and equality flags around the interface replay. |
| `helper-proofs-proof-before.json`, `helper-proofs-proof-after.json` | The same helper-auxiliary evidence around the full proof replay. |
| `replay-status.json` | Last recorded replay stage, whether in-memory kernel replay completed, whether all post-replay gates completed, and an error string where available. |

Declaration reports retain universe parameters, full raw type/proof expressions, and
constructor ownership. They are small targeted reports, not a copy of the full export.
An absent diagnostic class is recorded as absent rather than becoming an additional
proof obligation.

All these reports deliberately retain `accepted: false`. Even the stage
`native-object-saved` precedes the separate native object/entry replay and provider
issuance. The accepted provider receipt is the separate `native-proof-receipt.json`.
The workflow retains diagnostic reports, existing authentication records, resource
measurements, and logs for 30 days.

If kernel replay itself fails, the driver cannot promise a completed `.olean` checkpoint:
the replay API has not returned a checked environment. The diagnostic files preserve
the selection and mismatch evidence for that case. They are never treated as accepted
proof inputs. Closure-selection exceptions now also record their exact error text in
`replay-status.json` before the run fails.

## Validation scope

The source change was independently reviewed for constructor-family propagation and
preservation of the existing gates. Local preparation compared the protected declaration
bodies with the pinned failed driver and found them unchanged. No local Lean build or
kernel replay was performed during preparation. The workflow's cheap driver check and
subsequent receipts provide the execution evidence for the published revision.

The helper-auxiliary follow-up is prepared without a local Lean run. Python checks
exercise receipt-marker acceptance and rejection, and source comparisons preserve the
constructor, instance-anchor, theorem-identity, exact stable-type, standard-axiom, and
independent replay gates. Passing these preparation checks does not certify that the
archived helper auxiliaries equal the native ones or that the full replay succeeds.


## Follow-up: exact statement diagnostics and a preserved candidate

[Run 47635869850](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635869850),
at `cf63a199dd22cd534aa12082b310b02d684ffa14`, passed the five generated-helper
proof checks, completed closure selection of 139,353 declarations, and completed the
full in-memory kernel replay. The previously failing `MulEquivClass.map_mul` was selected
and relocated successfully. Post-replay helper and instance-anchor checks and exact
original-renamed root proof/type identity also passed.

The next gate did not establish
`HeckeSevenEighths.heckeL_zeroFreeStatement`. That driver used
`Kernel.isDefEqGuarded`, which returns false both for a completed negative comparison
and for a kernel exception. The retained diagnostic therefore does not establish which
kind of comparison failure occurred. The run exited 1 after 1:04:30, with peak RSS
13,288,824 KiB. Its retained log contains no explicit timeout or memory error; those
measurements do not resolve the guarded-comparison ambiguity.

The authenticated diagnostic artifact is `15984740325`, 278,292 bytes, SHA-256
`92896804e6e65a772cd83794bb4d51d301846b90f0e452212846e344b5c6b945`.
No final native object or accepted provider was issued. The transitive root axiom gate
and independent final-object/entry replays were not reached.

### What this follow-up changes

The final target check uses `Kernel.isDefEq` directly and records one of `match`,
`mismatch`, or `kernel-comparison-error`. An error has `matches: null` and
`comparisonCompleted: false`; it is never relabelled as a completed mismatch. A
`comparison-started` record is written first so that interruption remains visible.
The acceptance condition is still an exact positive kernel comparison with the unchanged
native public statement.

Before replay, `original-statement.json` retains the raw original theorem type, its
permitted renaming, the expanded native statement, directly relocated constants in the
public signature, and the original/native/renamed declarations and moved dependencies
of those constants. These are diagnostic expressions, not new equivalence proofs.

After kernel replay, all post-replay helper and instance checks and exact source
proof/type identity must pass before saving `HuTransportedCandidate.olean`. The candidate
has its own module name and lives under `quarantine/`; it is not written to
`objects/HuTransportedProof.olean`. Its checkpoint explicitly says `accepted: false`,
`exactTargetChecked: false`, `axiomCheckCompleted: false`, and
`independentReplayCompleted: false`. The ordinary accepted-provider path still requires
the exact target, transitive axioms, independent native object replay, independently
replayed solution entry, and the unchanged `native_gate.py issue` requirements.

The prior run did not save this candidate. The next run therefore needs to perform the
transport once to create the reusable checkpoint; its earlier successful in-memory state
cannot be recovered from the diagnostic JSON alone.

### Fresh-process diagnosis and continuation integrity

After a failed provider attempt, the workflow preserves hashes for the candidate and
challenge object families, original input provenance, compiler and Mathlib pins, exact
project configurations, original source files, and existing logs. Later restoration from
GitHub must additionally authenticate the artifact ZIP against GitHub's published digest;
the internal manifest is an integrity record, not an independent proof of origin.

The workflow then runs two separately bounded diagnostic processes against the retained
candidate: a fresh-process axiom/target inspection and an independent exact-object kernel
replay. The inspection gets a 20-minute process budget; candidate replay gets 90 minutes.
A timeout terminates the entire process group, including Lean under `/usr/bin/time`.
Neither operation issues an accepted provider or changes the earlier provider result.
In particular, a successful fresh diagnostic comparison does not automatically promote
the candidate. Both outcomes are recorded with `accepted: false` and
`providerIssued: false`.

The fresh inspection explicitly imports the challenge and candidate with `importAll := true`,
retaining private proof bodies. Only the authenticated challenge object is copied into the diagnostic native-import
path; partially emitted provider objects are not import sources for this inspection.
The verifier requires the same native challenge and independent checker, rejects changed
candidate bytes, omitted hashes, changed configurations, unsafe paths and extra
quarantined Lean objects, and records original/current diagnostic-driver hashes.

The workflow uploads the sealed candidate bundle immediately after sealing, before
fresh inspection or the longer independent candidate replay. Later diagnostic failures
therefore do not postpone preservation of that completed work. Both the small diagnostic
reports and the separate candidate bundle request 30-day retention. Successful native provider issuance skips redundant candidate diagnosis and
candidate replay. The ordinary public statement, helper sources, axiom policy, runner,
and provider-issuance code are unchanged.

### Preparation checks

Twelve Python fixture tests exercise checkpoint-integrity rejection, using explicitly
inert bytes rather than compiled Lean objects. They do not claim theorem acceptance.
The workflow runs those checks and its Lean-only driver smoke before downloading the
large original export. Static review checks preservation of the existing helper,
constructor, anchor, source identity, axiom, independent replay, and provider gates.
No local Lean run is used during preparation; the hosted smoke remains the first actual
compiler check for the revised driver.
