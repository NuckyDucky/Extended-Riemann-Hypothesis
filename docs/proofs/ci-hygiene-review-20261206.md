# CI hygiene review — 6 December 2026

## Findings and scope

The failed Actions runs have several distinct causes: workflow configuration and tooling errors, rejected Lean elaborations, proof-transport interface mismatches, resource limits, and a false axiom-list rejection. Some failed overall runs also contain independently accepted components. Those components remain useful evidence within their recorded scope; they do not make the unfinished remainder accepted.

This review accounts for the failure and cancellation groups in a baseline inventory of **1,057 runs across 38 workflows**. The inventory contains **65 failures, 106 cancellations, 884 successes, and two runs without a completed conclusion**. These are run-level counts; different jobs or stages within one run may have different outcomes. The inventory spans 17 November through 6 December 2026; exact creation timestamps are retained in the companion ledger. Later repair runs and newly completed stages are reported separately below, so they do not silently change these baseline counts.

The review examined run/job metadata, selected raw logs, archived receipts and object manifests, and pinned source comparisons. It does **not** claim that all 1,057 runs received a fresh kernel inspection, that every successful badge is a proof receipt, or that every historical artifact remains downloadable. No Lean compiler or proof checker was executed locally during this review. The new execution described below occurs in separate GitHub Actions jobs.

The historical review outside the refactor and current proof branches covers 827 inventory runs, including 27 failures and 26 cancellations. The remaining failure groups are covered by the refactor/current-branch review. The complete failure census appears at the end of this document.

## What each kind of result establishes

| Recorded result | Acceptance boundary |
|---|---|
| A successful planning or opt-in job | The plan was generated. A skipped proof matrix supplies no proof-replay result. |
| An archive-integrity or preservation success | The checked files, hashes or copied artifacts met that workflow's preservation conditions. |
| A lexical repository scan | Search results were produced; a keyword hit is review evidence, not a kernel verdict. |
| A successful driver smoke test | The audit/transport program compiles or starts under the pinned API. Its mathematical targets still require their own checks. |
| A successful source compile and named axiom audit | The stated declarations elaborated under the recorded environment and passed that axiom policy. Their printed hypotheses remain part of the result. |
| An independent exact-object kernel replay | The identified object was checked by that replay path. A subsequent exact-interface comparison or production closeout may still be required. |
| A failed or cancelled overall run with an earlier accepted stage | The earlier stage retains its source-bound receipt. Acceptance does not extend to later unfinished stages. |

An additional distinction matters for the spectral question: a proved imported RH/GRH theorem may itself have only the ordinary logical axioms. A standard-three-axiom report therefore does not establish independence from that theorem. The spectral audit separately traverses declaration types and proof bodies and checks an explicit boundary of named RH/GRH dependencies. Its application control is expected to find the actual imported-RH use. [Audit design and sources](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/181)

## Current repairs and their observed status

These are subsequent repair observations, not completed outcomes retroactively assigned to the baseline runs. Status is recorded as of this review's handoff; later results must be read from the linked run and its receipts.

| Area | Repair and latest recorded evidence | What is still pending or unresolved |
|---|---|---|
| Spectral provenance, [PR 181](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/181) | After the prerequisite smoke, the [core job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749005) passed: 41 source modules, two exact-root replays and all 18 configured declaration targets. The authenticated receipt records no dependency path to the specified RH/GRH boundary. | The [application-control job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749004) is still running. Core acceptance concerns the recorded targets and boundary. |
| Theta character bridge, [PR 182](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/182) | After the concrete adapter's namespace error, [commit 3c220a85](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/3c220a85151f809a8563a3281f0ecf34fa2c7d2f) changes `Metric.mem_sphere_zero_iff_norm` to the existing root lemma. **Both jobs passed** in [retry 47635374201](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635374201). The authenticated concrete receipt accepts all nine targets with the ordinary three axioms and exact-root replay; 957 libraries were restored and both adapters rebuilt. | Concrete character and Euler-product identities are accepted within their printed types. Identifying this ideal-class character with the abstract adelic input remains a separate obligation; no RH result is claimed. |
| Standalone AxiomMath transport, [PR 183](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/183) | [Commit fcd88b3c](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/fcd88b3c) adds candidate preservation and detailed interface diagnostics before acceptance. [Run 47628758082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628758082) passed smoke, input authentication and the authentic original-signature gate; full transport is running. | The previous exact stable-statement mismatch remains unresolved. Any preserved candidate remains separate from an accepted provider. |
| Native Hu transport, [PR 184](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/184) | [Run 47629735642](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629735642) failed during closure selection on `HeckeSevenEighths.HeckeCharacter._proof_1`. [Commit cf63a199](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/cf63a199dd22cd534aa12082b310b02d684ffa14) adds exact original/native helper-proof checks before reuse. In [retry 47635869850, job 146038795257](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635869850/job/146038795257), pinned Lean installation, repaired-driver smoke, authenticated input fetch and 30-day input preservation passed. | Full native replay is in progress. There is no accepted native provider; the earlier projection obligation and subsequent acceptance gates remain pending. |
| Quartic comparison parser, [PR 185](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/185) | [Commit fa676dbcfb5094c0dff205e2e89ce69952418ddc](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/fa676dbcfb5094c0dff205e2e89ce69952418ddc) contains the narrow comma-split/whitespace-strip correction. All twelve Python regression tests passed in [run 47630371648](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47630371648). | This latent issue did not cause the recorded 130-minute timeout. Parser tests do not supply the missing whole-export replay result. |

### Spectral audit: implementation errors before the mathematical check

Three baseline spectral runs failed during early audit-program compilation. The first reported that `Lean.Options.setNat` was unavailable; after that correction, the remaining failure was an unsatisfied `MonadWithOptions CommandElabM` instance. The latter appears in both jobs of [run 47620317479](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620317479). These runs did not produce a declaration graph or a proof-root acceptance.

The repair uses the pinned command elaborator's `withScope` API to set and restore pretty-printing options while retaining full type output. A small prerequisite job now compiles the auditor before the expensive Mathlib/project work. Its smoke passed, and the subsequent core job completed during this review. [Pinned Lean command API](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/Command.lean), [successful smoke](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011625806)

The authenticated core artifact checks 41 source modules and independently replays the exact `SuperZeta.UnitSpectrum` and `SuperZeta.MellinRootPeeling` objects. All 18 configured targets pass. The combined dependency graph contains 59,061 declarations, traversing both types and proof/definition values, with constructor and recursor edges included. The independently traversed axioms agree with Lean's cached reports and contain only `propext`, `Classical.choice` and `Quot.sound`. No path reaches the recorded forbidden boundary. [Core artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/artifacts/15978342990), [retained receipt provenance](../../verification/ci-hygiene-20261206/evidence/spectral-core/provenance.json)

The boundary consists of `LFunction_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `riemannHypothesis`, `RiemannHypothesis`, `DirichletLZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, and the entire `ERH.StableCompactDirichlet` namespace. This establishes the absence of a transitive proof/type dependency on that boundary for the listed targets. It is a scoped construction-independence result; it does not establish universal semantic independence, novelty, or a whole-repository ERH conclusion. The receipt explicitly leaves `actualApplicationPositiveControlChecked` false because that separate job has not finished.

| Core namespace | Accepted configured targets |
| --- | --- |
| `SuperZeta.Spectrum` | `determinant_hasSum`, `newton_convolution`, `first_four_unit_coupling_traces` |
| `SuperZeta.UnitSpectrum` | `determinant_product`, `root_hasSum`, `continuation_analytic`, `equality_iff_riemann_zero`, `difference_order` |
| `SuperZeta.CorrectionHighBand` | `reference_bound`, `relative_error`, `nonzero` |
| `SuperZeta.MellinRootPeeling` | `angle_order`, `finite_decomposition`, `relative_error_bound`, `recover_each_root`, `residual_shift_limit`, `read_residual`, `recover_from_mellin_alone` |

The [declaration excerpt](../../verification/ci-hygiene-20261206/evidence/spectral-core/core-declarations-excerpt.json) retains the full target types/results, nine printed mathematical definitions and the precise boundary. It is labelled as an excerpt. The omitted full graph remains bound by its original report hash and authenticated artifact, rather than being represented as a new replay.

### Theta: the concrete namespace repair passed after dependency recovery

[Run 47620596036](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036), at `1fb0057206383cd84297a98b2cd80655ae3023f1`, **accepted the abstract character stage**. Its source compiled, its twelve exports received the required type/axiom checks, and its exact object passed independent replay. The abstract result retains its explicit cubic and anticyclotomic character hypotheses; it does not assert that an actual ideal-class character has already been realized as that adelic input.

The concrete discriminant-23 stage then reached the old 80-minute limit while compiling `ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceCyclotomicFrobeniusLift`. The concrete new theorem had not yet reached its own compilation. The checkpoint contained 850 completed records, and the interrupted module was absent. This is a dependency-build timeout, with no observed rejection of the new concrete statement. [Historical diagnostic artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036/artifacts/15977922421), [historical dependency checkpoint](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036/artifacts/15978052275)

The repair preserves both distinctions. It restores only eligible library objects authenticated by run/repository identity, archive digest, source/compiler pins, source hashes, imports, compiler options, object hashes and dependency closure. It rebuilds new adapter objects and reruns selected theorem/axiom/kernel gates. An offline Python check of the actual archive restored 849 eligible library records and left 110 modules pending in the 959-module concrete plan; the abstract adapter is intentionally rebuilt. That offline check used authenticated recorded source-hash/import fixtures. CI still compares actual fresh checkout bytes. New diagnostic and dependency artifacts are retained for 30 days, after either success or failure. [Repair and acceptance rules](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/182)

The fresh abstract job has now passed as well. Its authenticated [receipt](../../verification/ci-hygiene-20261206/evidence/theta-abstract/accepted.json) lists the twelve audited declarations and exact-root replay, with `selectedStage: abstract` and `allThetaStagesCheckedInThisJob: false`. The [preserved provenance](../../verification/ci-hygiene-20261206/evidence/theta-abstract/provenance.json) binds the original ZIP, stage receipt and replay log. This confirms repeatability of the abstract result; the concrete outcome below is separate.

The concrete successor [job 146017965909](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629327305/job/146017965909) restored **849** library modules and completed **109** more records. It then failed at `Discriminant23ThetaCharacter.lean:33` because `Metric.mem_sphere_zero_iff_norm.mpr` is unavailable. Pinned Mathlib generates the lemma at the root namespace; [the one-line repair](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/3c220a85151f809a8563a3281f0ecf34fa2c7d2f) uses `_root_.mem_sphere_zero_iff_norm.mpr`. The compiler returned exit 1, and the later error-recovery `sorryAx` prints produced no accepted concrete result. This stop was a name-resolution error, not another timeout. [Authenticated diagnostics](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629327305/artifacts/15980705830)

The [new checkpoint](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629327305/artifacts/15980028277) preserved 958 completed records: 957 library modules and the abstract adapter. In the successful [retry 47635374201](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635374201), restoration actually recovered **957** authenticated libraries and both adapter modules compiled afresh. The [concrete job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635374201/job/146037175300) then passed the nine declaration type/axiom audits, printed-definition check and independent replay of `Discriminant23ThetaCharacter`. The source compile and root replay each returned exit 0. The abstract job also passed separately.

The authenticated [concrete receipt](../../verification/ci-hygiene-20261206/evidence/theta-concrete-run-47635374201/accepted.json) records `accepted: true`, `selectedStage: concrete` and `allThetaStagesCheckedInThisJob: false`. All nine targets use only `propext`, `Classical.choice` and `Quot.sound`. They cover the actual discriminant-23 circle character, injectivity, cube/inverse/recovery identities, two class-weight identifications and its Euler product on `1 < Re w`. The receipt retains the explicit limit: identification with the abstract adelic input is not established here, and no RH result is claimed. [Original artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635374201/artifacts/15981795957), [preserved provenance and hash checks](../../verification/ci-hygiene-20261206/evidence/theta-concrete-run-47635374201/provenance.json)

Small original receipts and raw audit/replay logs are retained alongside a clearly labelled stage-receipt excerpt. The excerpt omits bulk dependency records; their complete original receipt remains bound by its SHA-256 and authenticated artifact. The earlier abstract receipt and all historical failure evidence remain unchanged.

### Finite Dottie certificate reinforcement: two rejected elaborations

Both [47614653870](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47614653870) and [47615311154](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154) failed on the same two unavailable `abs_add` references in `DottieReinforcementCore.lean`, at lines 73 and 87. The second run compiled 65 pinned public inputs and three existing scoped weighted modules before reaching that error.

The correction uses the pinned Mathlib theorem `abs_add_le`; it changes neither the inequalities nor the certificate statements. The failed elaboration printed a provisional `sorryAx`, but the compiler rejected the module and no stage acceptance was issued. This was not an accepted proof containing an extra mathematical axiom. The later height-100, Hu-provider and height-31 stages were not reached in those failed runs. [Second run's raw evidence](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154/artifacts/15972569026), [pinned absolute-value source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean)

The baseline also records two cancelled reinforcement attempts and an unfinished successor, [47617111445](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47617111445). Neither cancellation nor an unfinished successor supplies the later certificate acceptance.

## The two genuine native transport boundaries

### AxiomMath: kernel replay returned, but the exact public interface differed

The last baseline standalone AxiomMath attempt, [47408593069](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069), authenticated the original signature, parsed 233,698 declarations and completed eleven relocation-closure passes. Its diagnostic record shows 113,343 selected/relocated declarations. The renamed graph returned from kernel replay, after which the exact stable-interface gate rejected the quantitative theorem:

```text
Transported theorem AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero:
exact stable statement differs: AxiomDedekindStableChallenge.statement
```

The recorded command exited 1 after 75 minutes 11 seconds, with peak resident memory 11,728,976 KiB. The observed failure was the exact-statement comparison, not a timeout or recorded out-of-memory termination. The old runner saved its object only after that gate, so its small diagnostic archive contains no reusable accepted object. [Original driver](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/verification/axiom-main-native/AxiomMainNativeReplay.lean), [diagnostic artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069/artifacts/15889235255)

The required stable statement is the existence, for every number field, of the specified continuation agreeing with Dedekind zeta on `1 < Re s`, with nonvanishing when `31/32 < Re s` and `s ≠ 1`. The new diagnostic repair preserves that exact target. It saves a separately named quarantined candidate after replay and original-renamed identity checks, then retains the exact-target, axiom, independent replay and accepted-provider gates. Candidate preservation is useful progress in diagnosis; it is not a substitute for the failed interface obligation. [Unchanged challenge](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/verification/axiom-main-native/AxiomDedekindStableChallenge.lean), [PR 183](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/183)

The inventory contains six failed standalone attempts. Their distinct stops are listed below; the latest exact-interface diagnosis is not assigned retrospectively to every attempt. Success in the separate Dottie paired-score workflow does not supersede this standalone interface failure.

An initial new hygiene smoke attempt, [47628617695](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628617695), failed on a driver typo and was corrected before [47628758082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628758082) passed its early smoke and input gates. Both are outside the 1,057-run baseline. The early success validates that repair stage; it does not resolve the older exact-statement mismatch.

Five older diagnostic ZIPs were downloaded and checked against GitHub's artifact digests; the latest diagnostic was already authenticated for the repair. Sixteen exact historical transport/resource/signature log excerpts from the six ZIPs are preserved with [run, commit, ZIP and retained-file provenance](../../verification/ci-hygiene-20261206/evidence/axiom-main/provenance.json). Their redirected transport logs provide the following distinctions:

| Failed AxiomMain run | Actual recorded stop | Later progress and acceptance boundary |
|---|---|---|
| [47369389698](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47369389698) | Driver elaboration fails at an unexpected `private` token. Its streaming producer subsequently reports `BrokenPipeError` because the consumer exited. | Later drivers elaborate and parse the original export; this is why smoke now precedes the expensive input step. |
| [47370358163](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47370358163) | Missing native signature inputs `CommCStarAlgebra.toNormedCommRing` and `instCommCStarAlgebraComplex`. | Later runs pass original/native theorem-signature agreement. That is a prerequisite repair. |
| [47378517573](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47378517573) | Kernel mismatch at `AxiomMainArchived.MulEquivClass.map_mul`: a `MulHomClass` parent is produced where multiplicativity is required. | Later AxiomMain constructor-family guards advance beyond this declaration. The separate Hu driver retained this defect until the new repair. |
| [47389034345](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47389034345) | Kernel mismatch at `CategoryTheory.Limits.PreservesColimitsOfSize.preservesColimitsOfShape`, between an `autoParam`-bearing native signature and the relocated field type. | Later runs advance beyond that declaration. |
| [47396281795](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47396281795) | Kernel mismatch at `AxiomMainArchived.Complex.Gamma_eq_integral`: native `GammaAux` appears where relocated `GammaIntegral` is required. | The latest historical run completes in-memory replay of the relocated graph. |
| [47408593069](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069) | After graph replay and original-renamed identity checks, the exact external stable-statement gate rejects the result. | This is still unresolved. The new run preserves a quarantined candidate and diagnostics without accepting a provider. |

Advancing through these failures documents transport progress. It does not turn the latest rejected native interface into acceptance, and this nonvanishing-strip target is not a critical-line RH statement.

### Hu: the original export and the current native interface are separate obligations

The authentic original Hu export has an earlier successful stable-kernel verdict. The repository's [export receipt](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/verification/stable-hecke/export-receipt.json) identifies the original Rogerhu12 source and the 4,154,021,888-byte export, with SHA-256 `0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee`. That result checks the export; inserting it into the current native Mathlib environment is an additional obligation.

The last baseline native attempt, [47407847312](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47407847312), passed helper, coefficient-proof, instance-anchor and completion-homomorphism agreement checks. It then failed inside kernel replay at `HuArchived.MulEquivClass.map_mul`. The inferred result was `MulHomClass F A B`, whereas the archived declaration required the multiplicativity proposition `∀ f a b, f (a * b) = f a * f b`.

The pinned source comparison explains the mismatch: the old `MulEquivClass` contains a direct `map_mul` field; the stable class extends `MulHomClass`. Matching an inductive's outer type and constructor names therefore does not ensure that its projection indices have the same field types. [Original class source](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/Algebra/Group/Equiv/Defs.lean), [stable class source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Equiv/Defs.lean)

The failure occurred after selection of 123,975 declarations, during `Environment.toKernelEnv.replay`, before the exact theorem check or native object save. The command exited 1 after 58 minutes 50.84 seconds, with peak resident memory 13,277,412 KiB. No accepted native provider resulted. It is a concrete transport mismatch, not a recorded resource timeout.

The source-reviewed repair compares constructor types before native inductive reuse, checks moved constructor-field dependencies on every closure pass, and traverses reused signatures so relocation propagates through families. Independent comparison found the existing helper/anchor, original-term/type, exact stable-target and standard-axiom checks unchanged. Diagnostic files remain marked `accepted=false`; the native object remains gated by replay and post-replay validation. The subsequent closure failure below occurred before kernel replay, so this projection repair still awaits execution through its original rejection point. [PR 184](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/184)

The later hygiene [run 47629735642](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629735642) stopped earlier, during closure selection: `Helper HeckeSevenEighths.HeckeCharacter would require relocation. Changed direct dependencies: #[HeckeSevenEighths.HeckeCharacter._proof_1]`. The native-owner filter allowed the fixed public helpers but omitted this generated helper proof. The first closure pass selected 122,048 declarations and marked 122,088 for relocation; the command exited 1 after 41:01.71. It did not reach kernel replay or issue a native provider. [Authenticated diagnostics](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47629735642/artifacts/15980602599)

The [published follow-up](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/cf63a199dd22cd534aa12082b310b02d684ffa14) permits only direct `_proof_*` children of the four fixed public helpers, after exact theorem-kind, owner, universe-parameter, type-expression and proof-expression agreement checks. Those checks run before and after replay; provider issuance additionally requires their matching agreement markers in both interface and full-proof logs. Existing target, axiom and independent replay gates remain in place. The [new hosted run 47635869850](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635869850/job/146038795257) has passed pinned Lean installation, repaired-driver smoke, authenticated export fetch and 30-day input preservation. Full native replay remains in progress; the helper comparisons and complete provider acceptance are not yet reported as passed.

The eight baseline native/provider failures were inspected as a progression of distinct gates, not classified from their workflow titles:

| Failed native/provider run | Actual recorded rejection |
|---|---|
| [47342158493](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47342158493) | Interpreter memory abort while compiling `AxiomDedekindStableChallenge`. |
| [47344667951](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47344667951) | Interface rejects `HeckeCharacter` because of a non-native dependency requiring relocation. |
| [47346238725](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47346238725) | Full transport rejects `HeckeCharacter` relocation through the adèle-ring instance/principal subgroup. |
| [47369676929](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47369676929) | `HeckeCharacter` would relocate through `Field`/`NumberField`. |
| [47378013540](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47378013540) | `IsUnramifiedAt` would relocate through `adicCompletionIntegers`. |
| [47386687375](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47386687375) | `coeff` would relocate through its three coefficient proof declarations. |
| [47396830082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47396830082) | `IsUnramifiedAt` would relocate through `IdeleClassGroup.ofAdicCompletion`. |
| [47407847312](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47407847312) | Kernel rejects the `MulEquivClass.map_mul` projection described above. |

Recovered diagnostic artifacts for these attempts were authenticated against their recorded bytes. The latest baseline run's successful helper/coefficient/anchor checks show progress through earlier gates. They still do not issue the native exact-theorem/provider result, and unrelated paired-score greens cannot do so.

## Dottie production: rows, prerequisites and final closeout

### The old packed timeout tails have later row-level coverage

[Run 45210378405](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45210378405) had 36 proof-row jobs plus a plan. Thirty-four row jobs succeeded; two reached the 335-minute step limit. Their last clean printed row reports left ten rows unconfirmed by those jobs:

| Old job | Requested range | Missing tail | Later source-bound coverage |
|---|---:|---:|---|
| [137817465708](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45210378405/job/137817465708) | 6519–6966 | 6962–6966 | [Stable packet 8, part 3](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118/job/144963641347), rows 6821–6966 |
| [137817466052](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45210378405/job/137817466052) | 11532–11790 | 11786–11790 | [Stable packet 23, part 3](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118/job/144963651451), rows 11706–11790 |

The later stable jobs explicitly report those ten rows and complete their source-hash and independent-replay gates. This comparison was tied to original production proof commit `bb333dc2511ba979a53f19b14f4212ab3f198bc3`, authenticated support-source bytes and generated-row hashes. Comparing the old and stable generators found checkpoint-spooling additions, with the emitted Lean row text unchanged.

Crucially, **all 23 later green runs of the old packed workflow had a successful plan and a skipped proof matrix**. Their green badges do not repair the timeouts. The separate stable row checks supply the relevant later evidence. That resolves the ten-tail-row question, while the separate prerequisite and final-closeout obligations remain distinct. [Old workflow follow-up example](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45300774645), [stable production run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118)

### The Dottie prerequisite axiom rejection was repaired without changing the candidate theorem

The stable production prerequisite job [144963636148](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118/job/144963636148) stopped at module 88 of 596, `DottieReferenceCandidate`, reporting a nonstandard axiom. The candidate source was unchanged in the later successful run: Git blob `bbd14c6f56acf16f71e0c5350e9a32cb969d0fc1`, source SHA-256 `5a977bdb14fd5723528f41eb7dadb4901cd3387c0066d490f9bbcb5327e6f3de`.

The old parser split an axiom payload only on the exact string `", "`. Lean can print the three standard axioms across several lines. An earlier actual log prints this candidate's list that way, so the old parser can treat the entire payload as one unrecognized token. The failed console did not expose the rejected token; this diagnosis is supported by the source, the earlier actual output and the source-identical successful rerun, rather than an invented missing line from the failed console.

The repaired checker splits on commas and strips whitespace, retains the standard whitelist, and checks report coverage. The later [run 47368929021, job 145166242967](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47368929021/job/145166242967) completes the same 596-module prerequisite closure. It authenticates transported Windows checkpoint inputs, independently replays the exact objects on Linux, and reprints their named axiom reports. Its log reaches `[596/596] DottieHeightVerification`. [Failed runner](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/4162ee4f5221b49060dfa1447f4aba457339596e/tools/dottie-compute-pilot/replay-stable-dottie-closeout.py), [successful runner](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/ea52c74d4694a66a0651d0fce095813fb3fe4d9f/tools/dottie-compute-pilot/replay-stable-dottie-closeout.py)

The successful prerequisite artifact had one-day retention and was no longer listed at review time. This conclusion rests on the successful log and the exact enforcing source, not a newly downloaded acceptance file.

The receipt does **not** supply all 16,126 production rows, the 42 row-dependent closeout modules, or the seven-root production conclusion. `DottieReferenceCandidate`'s positivity theorem still takes its exact row-span equality as a hypothesis. The failed production run's final closeout was skipped. Prerequisite acceptance and later row-level coverage must therefore be reported separately from complete production acceptance.

## Quartic recovery: accepted modular work and an unfinished extra replay

[Run 47392250911](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47392250911), job 145248417604, authenticated 45 producer artifacts, assembled the object graph, built and independently replayed 102 final modules, and saved an accepted six-root archive. It then exported fourteen named theorem targets and passed the exact statement/allowed-axiom comparison, printing `QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK 14`.

The downloaded [accepted archive artifact 15872341529](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47392250911/artifacts/15872341529) was authenticated against SHA-256 `82969184ded6b37f390e3955f4ab9594a473e968f2b88b47fdeac3f3fa263230`. It records 7,106 modules, six roots and 64 audited declarations. All 102 final-stage receipts match their graph hashes and record successful build/replay with `namedKernelReplay: true`. The six roots are `QuarticVerifiedKernel`, `QuarticStageCertificate`, `QuarticCrossAnalysis`, `StageAudit`, `QuarticDirectSign` and `Smoke`. Four final source compatibility changes are explicitly hashed in its source overlay.

The subsequent separate whole-solution NDJSON check, `leanchecker --silent --from-export`, timed out after 130 minutes. Its success marker and combined `accepted-comparison.json` were not issued. That additional missing result does not revoke the earlier modular archive and its independent final-module replays. It also cannot be filled in by the successful comparison that preceded it. [Recorded timeout and preceding stages](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47392250911/job/145248417604)

The challenge wrapper spells out the old theorem telescopes; the solution wrapper uses the current inferred types of those same archived proofs. Their exported bytes agree, as recorded in the seal. This supports the intended preservation comparison, not a second independent mathematical proof. The original scopes remain: for example, one directional/zero-on-line result uses `|a| ≤ 1/20` and `|t| ≤ 27/100`, while the cofinal-count and localization results retain their stated premises. [Challenge wrapper](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/8ac69ab46e0df790c2686011ea05b737f448824b/verification/quartic-kernel/stable-linux/assemble/OriginalQuarticChallenge.lean), [solution wrapper](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/8ac69ab46e0df790c2686011ea05b737f448824b/verification/quartic-kernel/stable-linux/assemble/PortedQuarticSolution.lean)

A later source review found the same fragile `raw.split(", ")` parser pattern in `assemble_recovered.py`'s `comparator_receipt`. The published comma/whitespace repair preserves the whitelist, target set and duplicate-report checks. All twelve regression tests passed on GitHub, including rejection of forbidden axioms, duplicate/missing declarations and missing completion markers. The parser lies after the timed-out operation and was **not** the cause of that recorded failure. The archive and export-seal artifacts were listed as unexpired through 11 December 2026 at review time; their retention status is not a new proof result. [Parser regression run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47630371648)

The seven recovered-assembly failures show a similar progression, with distinct observed causes:

| Failed recovered-quartic run | Observed stop | Later evidence and boundary |
|---|---|---|
| [47375072546](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47375072546) | HTTP 503 while fetching producer artifact 15854987157. | Later assembly authenticates all 45 pinned producer artifacts. This was input retrieval failure. |
| [47376849881](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47376849881) | `QuarticStageCertificate`, module 93 of 102, uses unavailable `Quaternion.mul_imK` and has a type mismatch. The build exits 1. | The hashed compatibility overlay uses `Quaternion.imK_mul` and the required explicit expression; later build and independent replay pass. |
| [47380184591](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47380184591) | `QuarticHeightAssembly`, module 97 of 102, receives closed-ball membership where a norm inequality is needed. | The overlay applies `Metric.mem_closedBall.mp` and `dist_eq_norm`; later build/replay passes. |
| [47382847567](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47382847567) | `QuarticDirectSign`, module 101 of 102, fails its piecewise-integrability proof with unresolved set/decidability goals. | The overlay supplies the exact piecewise set and null-measurability proof. Later build/replay and standard-axiom checks pass. Provisional `sorryAx` output in rejected builds is not accepted evidence. |
| [47386107972](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47386107972) | Modular assembly succeeds; the fourteen-target comparison step exits 1. Its available artifact lacks the inner comparison stderr. The pinned challenge source ends in an unfinished `let qm :=`. | The next revision restores the missing final theorem tail. This is a source diagnosis, distinct from a recovered compiler error. The completed wrapper later passes comparison. |
| [47387513541](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47387513541) | Modular assembly succeeds; the comparison launcher fails with `bwrap: loopback: Failed RTM_NEWADDR: Operation not permitted`. | The subsequent data-comparison route runs `Lake.Check.compareAt` and `Lake.Check.checkAxioms` directly on the sealed exports. All fourteen comparisons pass. |
| [47392250911](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47392250911) | The 102 final modules and fourteen exact comparisons pass; the separate whole-export replay times out after 130 minutes. | The modular archive is accepted within its recorded scope. The combined comparison/replay receipt remains incomplete. |

The corrected challenge wrapper has Git blob `03494821ffb5c1719772f3e9a7dc29c399e75534` in the last two runs; the solution wrapper is unchanged across all three comparison attempts, blob `055b5304015382258159c70cbbe6d6fddb25da0b`. The initial incomplete challenge had blob `769a8da018d668d37f88115cbc8edbbe53288417`. The compared repair restores the final statement tail, rather than deleting a hypothesis.

## Historical failures with verified follow-ups

The following table covers all 27 failures in the historical review outside the current/refactor lanes. The packed-row timeout is included in this total and is treated in detail above.

| Group and failed-run count | Observed failure | Verified follow-up and scope |
|---|---|---|
| Gemini repository scan — 1 | [47606689105](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47606689105): missing executable `rg`; then no output directory to upload. | [47606909466](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47606909466) completes and uploads the lexical repository scan. It is explicitly review evidence. |
| Quartic ideals — 12 | Repeated application mismatch at `DottieRetainedFarTail.lean:81`, ending in [45297329390](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45297329390). Provisional `sorryAx` reports belong to rejected elaborations. | [45300774580](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45300774580) builds the repair and audits 249 quartic/Dottie theorems. The source supplies the explicit cutoff and its existing kernel-checked premise. |
| Lean proofs — 1 | [44292825879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44292825879): project-axiom scan rejects the generated `polygonBound` loop specialization. | [44293822743](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44293822743) checks 622 declarations after replacing the tactic-level witness generator with explicit rational witnesses. Audit source and script blobs are unchanged. |
| Quartic orders — 1 | [45052458495](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45052458495), attempt 2: rejected generated specialization `quadraticChar._at.SuperZeta.HiddenQuarticQuaternion.atPrime._spec_1`. | [45053087007](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45053087007) checks 1,587 declarations and prints standard-only reports for named results. The replay/audit script is byte-identical. |
| Initial YAML failures — 7 | Height-orbit, number-field, quartic-projection and two-input workflows failed before jobs were created. Their pinned YAML independently fails to parse at unquoted `--only-binary=:all:`. | Later same-workflow executions run successfully. These records are configuration errors, not Lean or numerical rejections. Individual runs are included in the census below. |
| Plane atlas — 1 | [44629248742](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44629248742): disjoint/nonfinite enclosure at `gray_collision.json/illustrated_pixels/0/collision_h`. | [44629435367](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44629435367) reruns the associated interval calculations, reporting 10,924 accepted map points and 6,632 changed destinations. Numerical replay only. |
| One Hurwitz term — 1 | [44625797724](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44625797724): `ValueError: invalid string for arb()`. | [44625940377](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44625940377) verifies 82 readings, 46 chart fields and 30 attraction fields at 768 bits. Numerical replay only. |
| Archive integrity — 1 diagnosed | [44705731358](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44705731358): README size/checksum mismatch in `2026-11-20-two-input-map-v001`. | Same-branch [44705796222](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44705796222) passes file/manifest integrity. |
| Archive integrity — 1 unclassified | [44949134209](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44949134209) is failed, but its job endpoint returns no jobs and its pinned YAML parses. | The cause remains unknown. Later unrelated archive greens do not resolve this exact record. |
| Packed production — 1 | [45210378405](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45210378405): two row jobs exceed the 335-minute limit. | Later stable source-bound checks cover the ten missing tail rows; later plan-only greens do not. The global closeout remains a separate obligation. |

## Early refactor checks

These results distinguish actual resource failures from replay/interface rejections and missing diagnostics. Their later successes were checked at the affected target or component scope, rather than inferred from a matching workflow name.

| Area and failed runs | Observed failure | Later evidence and boundary |
|---|---|---|
| All-ranks cylinder, [47395214161](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47395214161) | The import-header audit exhausted its `-M1000` kernel memory cap. | [47396496704](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47396496704) and [47400631397](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47400631397) complete the same 22-module plan, including `PrimeHornAllRanks`, with all 22 kernel logs and 40 standard-axiom reports checked. The plan blob is unchanged; the cap is corrected to use the configured memory. |
| Shared stable results, [47309994334](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994334) | Both scopes fail with interpreter memory exhaustion at `FieldTarget`, exiting 134. | [47316595431](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47316595431) checks the same target lists: field scope builds 102 modules, replays five roots and checks eight axiom reports; spectral scope builds 208 modules, replays four roots and checks 54 reports. The target source files are unchanged in the compared repair diff. |
| Hu original export, [47312675472](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47312675472), [47313182441](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47313182441) | The first has no jobs and its exact GitHub validation annotation is unavailable; the next revision moves `runner.temp` from job-level to step-level environment configuration. The second reaches the stable checker but times out at 25 minutes. | [47328804222](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47328804222) passes the same original-export kernel obligation with a 155-minute budget. It does not issue a current native provider. The first run's exact configuration error remains uncertain. |
| Quartic canary, [47303561245](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47303561245) | `QuarticGridTail` kernel replay exhausts the 5 GB cap. | [47304947955](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47304947955) checks the same plan and same affected object at 7.5 GB, completing 58 modules and 20 named axiom reports. |
| Quartic archive, [47307338355](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47307338355) | The Block30 `prefix03` replay fails through the attempted 10 GB cap. | [47316141837](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47316141837) recovers that same prefix, which is consumed by the later authenticated 7,106-module modular archive. This is component recovery, not a retrospective green for the original full-archive job. |
| Dottie pilot, [47302720709](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47302720709), [47306127448](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47306127448) | The first rejects row 513 but its internal row log was not retained, so its exact compiler cause is unknown. The second explicitly reports row 513 interpreter memory exhaustion at 4.5 GB. | [47308331182](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47308331182) verifies the same two pilot rows, 513 and 514, at 7 GB and independently replays them; [artifact 15828305204](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47308331182/artifacts/15828305204) records exact source/object hashes. The later OOM must not be invented as the missing first log's error. |
| Initial production shards, [47308789870](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47308789870) | The `SharedImports` header snapshot exhausts 4.5 GB; downstream jobs are skipped. | [47309994118](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118) has all 108 row-shard jobs successful. Its independent prerequisite job fails and closeout is skipped, as detailed above. Successful rows therefore coexist with a failed overall run. |
| Prerequisite transport, [47357281327](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47357281327) | The Windows source/kernel/support ledger check rejects an LF/CRLF representation mismatch. | The compared repair adds deterministic CRLF normalization while retaining the other hash gates. [47368929021](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47368929021) then completes the same 596-module prerequisite closure; the remaining production consumers are still a separate obligation. |

These ten failed runs, the eight native Hu attempts above, the six standalone AxiomMath attempts, the seven final quartic attempts and the later stable-production prerequisite failure account for the refactor failure groups. Their specific scopes matter more than the overall color of the workflow that contains them.

## Cancellations and incomplete results

The 106 baseline cancellations fall into nine workflow groups. Cancellation by itself supplies neither proof acceptance nor a mathematical rejection. This review does not infer whether a cancellation was manual, concurrency-driven or infrastructure-driven without a corresponding record.

| Workflow | Cancelled runs | Consequence for this review |
|---|---:|---|
| Dottie paired-score pilot | 87 | 71 are on `refactor/lean-4.35`, 15 on the quartic publication branch and one on the height-band branch. Later successes in this workflow do not accept a cancelled snapshot or replace standalone Hu/Axiom transport gates. |
| One-sided Gaussian closure | 6 | No successful run exists in the baseline inventory. The attempted unconditional closure has no completed acceptance from these jobs. |
| Dottie certificate reinforcement | 2 | Interrupted attempts do not accept height-100, height-31 or provider stages. The two elaboration failures and unfinished successor are reported separately above. |
| Quartic final recovered assembly | 1 | [47374751837](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47374751837) supplies no completed assembly result. Later modular acceptance and whole-export timeout have their own evidence. |
| Archive integrity | 3 | These are interrupted preservation checks, with no independent mathematical conclusion. |
| Shared stable results | 2 | [47313182195](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47313182195) and [47310837824](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47310837824) do not establish those snapshots' shared proof results. |
| Dottie closeout prerequisites | 1 | [47311631516](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47311631516) is an interrupted prerequisite attempt; the later source-bound 596-module success is the relevant completed evidence. |
| Super Zeta graphs | 3 | Interrupted graph jobs; later graph-generation success is not a Lean theorem receipt. |
| Hurwitz/two-input replay | 1 | Interrupted numerical replay; the later numerical success retains its numerical scope. |

The six cancelled Gaussian attempts are [47590357813](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47590357813), [47591534308](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47591534308), [47592643390](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47592643390), [47593708216](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47593708216), [47594658238](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47594658238), and [47595082627](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47595082627). The branch's archive-integrity successes cannot substitute for its missing Lean completion. A failed or absent tactic-synthesis result would also not prove mathematical impossibility or independence; these cancellations do not even provide that final target result.

The [companion ledger](ci-hygiene-review-20261206.json) retains every cancellation ID, run URL, workflow identity, branch and commit, including all 87 paired-score interruptions. Its ID sets and counts are mechanically compared with the baseline inventory. Recording a cancelled run in that ledger is metadata coverage, not a claim to have inspected a proof that never finished.

## Remaining evidence boundaries

The review leaves specific obligations visible: completion of the spectral application-control audit; fresh concrete theta acceptance; the AxiomMath exact-interface mismatch; successful native Hu transport and provider issuance; the extra quartic whole-export replay; the complete production row/consumer closeout; and the unfinished one-sided Gaussian attempt. The spectral core and fresh abstract theta stage now have their own accepted receipts. These are different obligations with different prior evidence. The repaired parser and driver APIs do not erase any remaining obligation.

The historical archive-integrity failure has no useful job record and remains unclassified. The first Hu export attempt lacks its exact validation annotation, the first Dottie pilot lacks its internal row error log, and the first recovered-quartic comparison lacks its inner stderr. Those missing details are not filled in from later runs; the incomplete quartic wrapper is identified from its pinned source. Some expired artifacts can be supported only by saved logs and the source that enforced their checks. The source-reviewed repairs are described separately from the outcomes of jobs that execute them. None of these CI classifications, individually or collectively, is a broad mathematical verdict about ERH.

## Appendix: complete baseline failure census

The table groups all 65 failed runs by workflow identity. Display names changed during development, so the Hu native/provider attempts and both Hu export names are grouped by their shared workflow IDs. A link records the failed run; it does not assign the latest diagnosis to every earlier attempt.

| Failed run | Workflow group | Commit |
|---|---|---|
| [47620596036](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036) | Theta character bridge | `1fb005720638` |
| [47620317479](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620317479) | Spectral declaration provenance | `242f72a587fb` |
| [47619664818](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47619664818) | Spectral declaration provenance | `c4ce203c3d8b` |
| [47617644868](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47617644868) | Spectral declaration provenance | `383de2f0771f` |
| [47615311154](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47615311154) | Dottie certificate reinforcement | `ec5d4d722fe2` |
| [47614653870](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47614653870) | Dottie certificate reinforcement | `ca343c15ca31` |
| [47606689105](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47606689105) | Gemini Batch 1 repository evidence | `09dfc60c08a2` |
| [47408593069](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069) | Replay the standalone AxiomMath Main proof on stable Lean | `59fd0d22c791` |
| [47396281795](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47396281795) | Replay the standalone AxiomMath Main proof on stable Lean | `4399c6bc6115` |
| [47389034345](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47389034345) | Replay the standalone AxiomMath Main proof on stable Lean | `35a95c407f65` |
| [47378517573](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47378517573) | Replay the standalone AxiomMath Main proof on stable Lean | `97749523cdf8` |
| [47370358163](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47370358163) | Replay the standalone AxiomMath Main proof on stable Lean | `ab19420251ce` |
| [47369389698](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47369389698) | Replay the standalone AxiomMath Main proof on stable Lean | `2fbdd1bdf7b0` |
| [47407847312](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47407847312) | Native Hu / stable Hu provider | `dd978d97042a` |
| [47396830082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47396830082) | Native Hu / stable Hu provider | `e509986ddaca` |
| [47386687375](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47386687375) | Native Hu / stable Hu provider | `3cd99f0751f0` |
| [47378013540](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47378013540) | Native Hu / stable Hu provider | `a0a5745d9dd8` |
| [47369676929](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47369676929) | Native Hu / stable Hu provider | `05fc1887529e` |
| [47346238725](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47346238725) | Native Hu / stable Hu provider | `23afbc8a6a11` |
| [47344667951](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47344667951) | Native Hu / stable Hu provider | `6c3e219f60a0` |
| [47342158493](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47342158493) | Native Hu / stable Hu provider | `1de641efc3db` |
| [47395214161](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47395214161) | Lean 4.35 all-ranks prime-cylinder replay | `533e0f0c7c83` |
| [47392250911](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47392250911) | Quartic Lean 4.35 Linux final recovered assembly | `8ac69ab46e0d` |
| [47387513541](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47387513541) | Quartic Lean 4.35 Linux final recovered assembly | `d4713d1ed56d` |
| [47386107972](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47386107972) | Quartic Lean 4.35 Linux final recovered assembly | `48a3493cb19e` |
| [47382847567](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47382847567) | Quartic Lean 4.35 Linux final recovered assembly | `78348f0411d2` |
| [47380184591](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47380184591) | Quartic Lean 4.35 Linux final recovered assembly | `4b5f6b3ea3fa` |
| [47376849881](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47376849881) | Quartic Lean 4.35 Linux final recovered assembly | `54ee70008f91` |
| [47375072546](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47375072546) | Quartic Lean 4.35 Linux final recovered assembly | `1c7faf9dcfd2` |
| [47357281327](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47357281327) | Recheck the transported Dottie prerequisites on Linux | `2b893a031b83` |
| [47313182441](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47313182441) | Hu original export | `66b84528a93f` |
| [47312675472](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47312675472) | Hu original export | `576f968b24e2` |
| [47309994334](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994334) | Shared Lean 4.35 results on Linux | `4162ee4f5221` |
| [47309994118](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47309994118) | Lean 4.35 Dottie production shards | `4162ee4f5221` |
| [47308789870](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47308789870) | Lean 4.35 Dottie production shards | `7312c9def1a3` |
| [47307338355](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47307338355) | Quartic Lean 4.35 Linux archive | `54d1dcf9610e` |
| [47306127448](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47306127448) | Lean 4.35 Dottie production pilot | `71d4374dc2d0` |
| [47302720709](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47302720709) | Lean 4.35 Dottie production pilot | `95b84a04f55c` |
| [47303561245](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47303561245) | Quartic Lean 4.35 Linux canary | `dc3a5da85933` |
| [45326331226](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45326331226) | .github/workflows/dottie-height-orbit.yml | `94506de25ce0` |
| [45297329390](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45297329390) | Quartic ideals at 73 | `52c5b8092cb2` |
| [45296884789](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45296884789) | Quartic ideals at 73 | `fb66f67c13aa` |
| [45295112230](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45295112230) | Quartic ideals at 73 | `2fda94c7200e` |
| [45294218634](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45294218634) | Quartic ideals at 73 | `deb7a053fef3` |
| [45292156409](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45292156409) | Quartic ideals at 73 | `439c1e8ae0c3` |
| [45291525612](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45291525612) | Quartic ideals at 73 | `d74ef27d0914` |
| [45288598540](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45288598540) | Quartic ideals at 73 | `0bf3dd6d6ad2` |
| [45288287899](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45288287899) | Quartic ideals at 73 | `6e0002eb56e9` |
| [45287480427](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45287480427) | Quartic ideals at 73 | `a1ff909236dd` |
| [45285457245](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45285457245) | Quartic ideals at 73 | `516a35484932` |
| [45283832758](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45283832758) | Quartic ideals at 73 | `f1e7b3783750` |
| [45282614843](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45282614843) | Quartic ideals at 73 | `181cb4bbd239` |
| [45210378405](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45210378405) | Dottie packed production replay | `1a0fc12cbaf2` |
| [45052458495](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45052458495) | Quartic theta and quaternion orders | `a7900d9fd6ad` |
| [44968932216](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44968932216) | .github/workflows/number-field-replay.yml | `12507cf3a958` |
| [44836164709](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44836164709) | .github/workflows/number-field-replay.yml | `5196b4a071cd` |
| [44798931578](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44798931578) | .github/workflows/number-field-replay.yml | `0d9a76ebec31` |
| [44949134209](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44949134209) | Archive integrity | `4a86be8dbd92` |
| [44705731358](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44705731358) | Archive integrity | `e613fbd5f8d7` |
| [44947978425](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44947978425) | .github/workflows/quartic-projections.yml | `6629188fb013` |
| [44705609144](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44705609144) | .github/workflows/two-inputs-replay.yml | `188fe2cf8c11` |
| [44705394345](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44705394345) | .github/workflows/two-inputs-replay.yml | `aefe70988e2b` |
| [44629248742](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44629248742) | Dottie plane atlas | `e20a19c242e7` |
| [44625797724](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44625797724) | One Hurwitz term | `dbd7a9a04d16` |
| [44292825879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/44292825879) | Lean proofs | `e644c67b3cd2` |

**Coverage check:** 65 unique failed run IDs across 26 workflow identities, exactly matching the baseline failure set. The companion JSON also contains all 106 unique cancelled run IDs.

