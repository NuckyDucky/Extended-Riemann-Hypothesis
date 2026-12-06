# Bridge status map — 6 December 2026

## Completed-outcome update — 6 December 2026, 13:07 CST (19:07 UTC)

This update follows map commit `11cbe0fe8694ed31685afd35de9887d3006a5376` and historical baseline `9767040305a30acb7e7b3a6a3b092eb6c6dc5ab0`. All previously accepted scoped theorem nodes, mathematical dependency edges and the historical census remain unchanged.

**Hu's memory repair reached full replay and produced a reusable complete candidate.** [Run 47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879), source `4e7285406df51c81dd7ee9b640ee03771d2f8767`, job `146090129672`, passed the original root/helper/five-auxiliary/anchor identity checks and the one-shot selected-map kernel replay at the unchanged `-M13000` cap. It selected 139,353 originals from 255,014 archived declarations and saved 139,392 candidate declarations. Fresh independent `HuTransportedCandidate` replay passed in 35:42.40. The native target `HeckeSevenEighths.heckeL_zeroFreeStatement` returned a **completed mismatch**, also reproduced in a fresh process; the root axiom scan lists only `propext`, `Classical.choice`, `Quot.sound`. No provider is accepted. This is a genuine interface mismatch, not a new compiler error or resource failure. The run enables checkpoint-based diagnosis without repeating full transport. [Exact evidence and scope](../../verification/bridge-status-20261206/evidence/hu-memory-final/README.md), [artifact/file hashes](../../verification/bridge-status-20261206/evidence/hu-memory-final/provenance.json).

The transport process peak RSS was 14,925,644 KiB over 2:33:19; the independent replay peak was 8,402,152 KiB. Completion at the same Lean allocator cap is established; lower whole-process peak memory is not established. The original candidate-checkpoint snapshot predates the independent replay and remains unchanged. The complete quarantined candidate is artifact `15995084375`, SHA-256 `47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2`; no partial object is promoted.

**Spectral finished all dependencies and root replays, then hit the auditor's memory threshold.** [Run 47645913062](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062), source `c5bbff4f44405150c8f041d274a9f7a1b1caa79f`, job `146070809038`, completed 838/838 modules and freshly replayed `SuperZeta.UnitSpectrum`, `SuperZeta.MellinRootPeeling` and `SpectralDirichletApplication`. The auditor compiled, but its execution at `-M11000` exited -6 with `lean::memory_exception`. Its old log does not identify the precise allocation phase. The actual imported-RH positive control remains unaccepted; the separate 18-target core remains accepted. Checkpoint artifact `15992211469` contains the completed dependencies. [Exact failure and replay evidence](../../verification/bridge-status-20261206/evidence/spectral-auditor-memory/README.md), [artifact/file hashes](../../verification/bridge-status-20261206/evidence/spectral-auditor-memory/provenance.json).

The bounded next work is Hu declaration inspection from its authenticated candidate, followed by source-bound spectral memory smoke and checkpoint reuse. Axiom's uninspected `HasFDerivAtFilter` frontier requires actual declaration kinds, types, values and fields before a compatibility proof. No new follow-up is claimed as queued in this snapshot. Older running-state observations below are retained as history and are superseded by these completed outcomes. Every Lean compile and replay remains on GitHub.

## Historical handoff update — 6 December 2026, 06:56 CST (12:56 UTC)

This update follows published map `9767040305a30acb7e7b3a6a3b092eb6c6dc5ab0`. The theorem nodes, dependency edges, accepted records and original 1,057-run census are unchanged.

**Axiom component diagnostics completed successfully.** [Run 47648330927](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927), at `fc7ce377f654eac6d903624aac3d062375a41a4f`, completed eight comparisons without errors or timeouts: five matches and three mismatches. The actual-root topology arguments 5 and 9 and all three derivative declaration types match. The `DifferentiableOn`, `DifferentiableWithinAt` and `HasFDerivWithinAt` definition values mismatch. Separate kernel-checked witnesses cover indices 0, 1 and 6; witness 6 concerns the declaration type, not its definition value. The two exact topology terms are therefore no longer speculative causes at those positions. The omitted `HasFDerivAtFilter` frontier does not by itself determine declaration kind or the sole mismatch cause. `accepted`, `providerIssued`, `priorRootObligationDischarged` and `fullNativeInterfaceProved` remain false. [Raw results and limits](../../verification/bridge-status-20261206/evidence/axiom-component-probe/README.md), [artifact/file provenance](../../verification/bridge-status-20261206/evidence/axiom-component-probe/provenance.json).

**Hu memory repair passed hosted smoke; the main job has started.** [Run 47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879), at `4e7285406df51c81dd7ee9b640ee03771d2f8767` on PR 184, changes data lifetimes: it releases the full 255,014-declaration archive, retains a complete witness capsule, and consumes the 139,353 selected originals through a loop holding only names. The one-shot kernel replay and all proof/provider gates remain unchanged. No measured memory reduction, full replay or native acceptance is established yet.

At **06:56:41 CST on 6 December (12:56:41 UTC)**, [smoke job 146089992534](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879/job/146089992534) had passed all source/configuration checks, 43 hosted fixtures, full driver elaboration, kernel relocation smoke and artifact upload. [Main job 146090129672](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879/job/146090129672) had checked out the exact source, passed source/configuration checks and was installing the compiler. Original-export authentication/download and replay remained pending. Spectral continuation 47645913062 also remained in progress; its smoke had succeeded. This snapshot reports only the observation above; subsequent scheduled checks will be recorded separately.

The preceding Hu attempt [47651851346](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47651851346), at `7b12486ffd66460d0a421cbc327297ba745687fd`, passed the 31- and 12-fixture groups and all pins, then Lean rejected `row.startsWith` as a partial application at `HuNativeReplay.lean:600:40`. The provider job was skipped before original-export download. The retry changes only that memory-logger predicate to an explicit `String` lambda. Hu remains the priority; no Axiom repair or new Axiom run is queued by this update.

**The project now has accepted construction and finite-certificate components, focused continuation jobs, and explicit records of the connections still missing.** This document maps those boundaries. A running job or a prepared proof is not promoted to an accepted result.

[Machine-readable map](bridge-status-map-20261206.json) · [Full CI review and historical census](ci-hygiene-review-20261206.md) · [Broader 23-node theta/prime-cylinder map](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/1fb0057206383cd84297a98b2cd80655ae3023f1/docs/proofs/theta-lift-reinforcement-map.md)

The broader map records the arithmetic theta construction, ordered quaternion weights, prime cylinders, Mellin marks and the cofinal analytic criteria. This document updates selected execution states and adds concrete bridge tasks. It does not change the status of every source-reviewed result in that broader map.

## 1. Established results and current checks

| Workstream | Recorded result | Current continuation or remaining gate |
|---|---|---|
| New conditional Dottie bridge | **Ten declarations and the exact `DottieFiniteHeightBridge` root accepted** in [47644625153](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644625153). | The accepted statement retains the actual quadratic nonvanishing and class-factor count/line premises. It supplies neither premise at height 31. |
| Spectral construction | **18 configured targets accepted**, with independent replay of `SuperZeta.UnitSpectrum` and `SuperZeta.MellinRootPeeling`. The audited graph has no path to the specified RH/GRH boundary. | The separate [application positive control](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749004) exhausted its 170-minute dependency-build budget after 510/838 modules. Its actual graph check was not reached; [application-only continuation 47645913062](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062) is running. |
| New finite-idele character bridge | **Thirteen declarations and exact root accepted** in [47645204731](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645204731). Actual class character → finite-idele character preserves principal/uniformizer identities and prime/Euler coefficients. | Continuity, full ideles, conjugation and identification with the required Hecke-character input remain unsupplied. |
| Abstract theta adapter | **12 declarations accepted**, retaining the cubic, anticyclotomic and nontriviality hypotheses required by their statements. | The actual class character must still be supplied as the required full Hecke character. |
| Concrete discriminant-23 character | **Nine declarations accepted**: the actual Circle-valued character, class/prime coefficients and Euler product. | The actual character is now connected to finite ideles by the independently accepted thirteen-target bridge below. |
| Existing finite Dottie reinforcement | **41 declarations accepted across Common, LowHeight and Height100**, with four independent root replays. | The original FiniteClass, Height31 and Complete stages still require the native Hu provider and have no whole-run acceptance. |
| Native Hu transport | [Memory repair 47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879) passed original identity/helper/anchor gates, full selected-map kernel replay and fresh saved-candidate replay. | The exact native statement has a **completed mismatch**. The full candidate is quarantined and reusable for diagnosis; no provider accepted. Historical replay and earlier memory failures remain separately recorded. |
| Native AxiomMath transport | **Fresh independent replay of the saved candidate passed** in [47644316753](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753). Both candidate-root axiom reports remain the ordinary three. | The exact native statements still mismatch. The final summary is red because of those existing mismatches; it does not indicate another replay failure. No provider is accepted. |

“Accepted” above refers to the named source-bound compiler, type/axiom and independent-root checks. The printed hypotheses and exact field/height scope remain part of each theorem. A successful transitive axiom report alone does not establish independence from a proved imported RH theorem; the spectral graph audit addresses that separate question. [Spectral receipt](../../verification/ci-hygiene-20261206/evidence/spectral-core/accepted.json), [abstract receipt](../../verification/ci-hygiene-20261206/evidence/theta-abstract/accepted.json), [concrete receipt](../../verification/ci-hygiene-20261206/evidence/theta-concrete-run-47635374201/accepted.json)

## 2. Theta: the actual character is being connected to the accepted abstract adapter

Here `F23` is the actual quadratic field of discriminant −23. The verified source uses the upstream finite-idele divisor homomorphism, then the ideal-class map, then the project's already verified Circle character. It checks principal-idele triviality, values at every finite-place uniformizer, the cubic identity, and the exact prime coefficients and Euler product. The Euler-product statement retains **Re(w) > 1**.

| Connection | Status and exact boundary |
|---|---|
| Actual complex class character → Circle character | Accepted, including preservation of actual ideal and prime weights. |
| Finite idele → divisor → ideal class → actual Circle value | **Accepted:** all 13 declaration targets, printed definitions and exact-root replay. Principal and uniformizer identities retain the exact project coefficients. |
| Finite-idele character → full adelic/Hecke character | Still requires the topological and full-idele construction, star-to-inverse compatibility, and any nontriviality/field-transfer input required by the intended consumer. |
| Supplied cubic anticyclotomic Hecke character → norm-one `AutChar` adapter | Already accepted as a theorem with those hypotheses. It does not supply the missing actual Hecke character. |
| Character adapter → theta estimates for the intended sextic arithmetic data | Matching the actual fields, local coefficients and quantitative data remains an additional connection. |

The accepted algebraic step connects an actual project character to the upstream finite-idele language. The [authenticated receipt](../../verification/bridge-status-20261206/evidence/theta-finite-idele/accepted.json) records thirteen targets, each with the ordinary three axioms, and independent replay of `Discriminant23FiniteIdeleCharacter`. Its job restored 977 authenticated libraries and freshly compiled all three adapters; no new adapter objects or earlier acceptance receipts were reused. The abstract and concrete companion jobs also passed separately. [Exact type/axiom output](../../verification/bridge-status-20261206/evidence/theta-finite-idele/logs/Discriminant23FiniteIdeleCharacter-types-and-axioms.log), [provenance](../../verification/bridge-status-20261206/evidence/theta-finite-idele/provenance.json). It does not assert continuity or silently treat a finite-idele homomorphism as a complete Hecke character. [Repaired source at `baa77847`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/baa7784727ebf8c3e2560d4d04a4349331ef53f8/verification/theta-character-bridge/source/Discriminant23FiniteIdeleCharacter.lean), [PR 182](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/182)

## 3. Dottie: separate the checked certificate interface from the remaining suppliers

Here `L23` is `Discriminant23GaloisField`, the sextic splitting field of `X³ − X − 1`; its quadratic subfield is `F23`.

| Accepted stage | Audited declarations / replay roots | Region and certificate scope |
|---|---|---|
| Common | 18 / `DottieReinforcementCore`, `WeightedDottieForwardAudit` | Existing weighted certificate predicates, soundness/completeness and geometric conversion lemmas. |
| LowHeight | 13 / `DottieLowHeightReinforcement` | `0 < Re(w) < 1`, `\|Im(w)\| ≤ 7/6`; disks satisfy `\|T − 1/512\| + rₙ ≤ 7/6`. |
| Height100 | 10 / `DottieHeight100Reinforcement` | A **local band around height 100**, with `(\|Im(w)\| − 100)² ≤ 5/64`; disk fit is `(\|T − 1/512 − 100\| + rₙ)² ≤ 5/64`. This is not coverage of every height through 100. |

The three stage receipts retain their original hashes. Their small retained forms are explicitly labelled excerpts; raw type/axiom and replay logs are included. The omitted bulk compiled-input records remain bound by the authenticated original artifact. [Common excerpt](../../verification/bridge-status-20261206/evidence/dottie/Common-stage-receipt-excerpt.json), [LowHeight excerpt](../../verification/bridge-status-20261206/evidence/dottie/LowHeight-stage-receipt-excerpt.json), [Height100 excerpt](../../verification/bridge-status-20261206/evidence/dottie/Height100-stage-receipt-excerpt.json), [provenance](../../verification/bridge-status-20261206/evidence/dottie/provenance.json)

### The new independent connection

For a real height `H`, the conditional bridge takes two actual lower-level inputs: quadratic right-strip nonvanishing through `H`, and a complete class-factor count or equivalent critical-line location statement through `H`. The counted entire function must be explicitly identified with the project's actual `discriminant23CharacterFold`.

Factorization gives sextic nonvanishing; the existing disk geometry then gives the existing rational weighted certificate on every disk satisfying

`|T − 1/512| + rₙ ≤ H`.

The job **freshly compiled and independently replayed this bridge successfully**. All ten configured declarations passed their type/axiom audits with only `propext`, `Classical.choice` and `Quot.sound`. The exact [accepted receipt](../../verification/bridge-status-20261206/evidence/dottie-finite-height/accepted-conditional-bridge.json) records `conditionalBridgeOnly: true`, `height31InputsSupplied: false` and `originalUnconditionalIntegrationAccepted: false`. It restored 1,032 authenticated dependencies, then freshly compiled `DedekindFiniteStripCounts` and `DottieFiniteHeightBridge`; neither the new bridge object nor old acceptance receipts were reused. It supplies neither input at `H = 31`. The finite rational data are selected from an existence proof; the job does not evaluate a numerical coefficient table. [Source and scope at `b3aea1e2`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/b3aea1e25d4c18ac8e3b58f6c3ccc9d0488727bf/verification/dottie-finite-height-bridge/README.md), [PR 186](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/186)

`DottieHeight31BridgeIntegration.lean` makes the intended next connection explicit using the actual complete count at 31 and linked quadratic result. It is deliberately **unselected** by the independent job because its count import still needs the Hu-derived outer-strip supplier.

### The original supplier-dependent path

```mermaid
flowchart TD
    Hu["Native Hu provider: pending"] --> Count["Complete class count at 31: blocked"]
    Count --> Exclusion["Finite class exclusion: not reached"]
    Count --> Height["Original height-31 certificates: not reached"]
    Base["Linked quadratic input"] --> Height
    Core["Weighted certificate core: accepted"] --> Height
    Exclusion --> Complete["Original complete integration: not reached"]
    Height --> Complete
```

The complete class census states total count = critical-line count = 42 through `|Im(w)| ≤ 31`, and retains the nonvanishing supplier above `7/8`. The old run stopped before the FiniteClass, Height31 and Complete stages. The new conditional bridge supplements this path; it does not remove a supplier or replace any original acceptance gate.

## 4. Native transport: a checked renamed proof still needs the native interface

### Hu

[47635869850](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635869850) passed both earlier obstructions: generated-helper eligibility and the constructor/projection replay. It completed the 139,353-declaration in-memory replay, checked all five helper auxiliaries before and after replay, passed public-helper/anchor checks, and matched the transported root's proof and type to the permitted renaming of the original.

It then stopped at `HeckeSevenEighths.heckeL_zeroFreeStatement`. That old gate used `Kernel.isDefEqGuarded`, which turns either a completed negative comparison or an exception into `false`. Its log therefore does not distinguish an actual mismatch from a hidden comparison error. It stopped before the final root axiom gate, accepted-object save and independent provider replays. [Raw log](../../verification/bridge-status-20261206/evidence/hu/transport.log), [status](../../verification/bridge-status-20261206/evidence/hu/diagnostics/replay-status.json), [provenance](../../verification/bridge-status-20261206/evidence/hu/provenance.json)

The new job was designed to separate those outcomes and preserve a candidate after successful kernel replay. Its completed run 47644302412 stopped before replay of the relocated proof, so no such candidate was produced. The subsequent memory repair completed full replay and independent candidate replay, then reported a genuine native mismatch, as recorded in the completed-outcome update above. The unchanged native target concerns unitary Hecke characters of every number field, continuation with at most one simple pole on `Re(s)=1`, the specified coefficients on `Re(s)>1`, and nonvanishing on `Re(s)>7/8` away from that pole. All remaining exact-target, axiom and provider gates stay required. [PR 184](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/184)

### AxiomMath

[47628758082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628758082) completed the initial 113,343-declaration replay and original renamed root checks, then saved the unaccepted candidate. Both diagnostic target comparisons exhausted memory; the separate independent candidate replay reached its 30-minute limit. Those `matches: false` fields accompany **comparison errors**, not completed negative equality verdicts. [Candidate checkpoint](../../verification/bridge-status-20261206/evidence/axiom/quarantine/candidate-checkpoint.json), [comparison diagnostics](../../verification/bridge-status-20261206/evidence/axiom/quarantine/statement-diagnostics.json), [independent replay result](../../verification/bridge-status-20261206/evidence/axiom/quarantine/candidate-independent-replay.json)

The older [47408593069](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069) did return a completed negative definitional comparison. That obligation remains open. The earlier reports exposed differences involving relocated derivative predicates and printed topology expressions. The subsequent component probe checks the two actual-root topology terms equal while the three derivative definition values mismatch; a full checked compatibility theorem is still missing.

The fresh interface job in [47644316753](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724049) has now completed **both main and quantitative comparisons**. Each records `status: mismatch`, `comparisonCompleted: true`, and `matches: false`, in about 21 seconds. Neither comparison timed out or exhausted memory. Both actual candidate-root axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. Lean has therefore confirmed a definitional mismatch with the required native statements. A proved compatibility bridge remains a possible repair; these comparisons do not establish that the mathematical propositions are incompatible. The [independent candidate replay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724119) has since **passed** in 1,470.55 seconds with exit 0. The summary still refuses acceptance because the native-statement mismatches remain. `accepted` and `providerIssued` remain false.

The continuation reuses the authenticated saved candidate and separates independent replay from two fresh interface probes. It does not repeat full original transport or issue a provider merely because a probe finishes. The native target is the specified all-number-field continuation with nonvanishing on **Re(s) > 31/32**, apart from `s = 1`; it is not a critical-line RH conclusion. [PR 183](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/183)

**The AxiomMath and Hu continuations are separate tasks.** This map records no AxiomMath→Hu or AxiomMath→Dottie provider dependency. The observed dependency for the original height-31 Dottie stages is Hu→outer-strip supplier→complete class census.

## 5. All-height analytic inputs remain their own nodes

The original map already records the relevant ordered-paint, determinant, Mellin-mark and prime-cylinder connections. The finite bridges above do not by themselves supply the following quantified estimates:

| Input | Field and exact outstanding shape |
|---|---|
| Signed sextic complement | Actual `L23` prime coefficients versus the rational `lambdaClass` donor. The exact decomposition retains the signed endpoint remainder, prime-power differences and centering; its needed bound must be supplied. |
| Sextic cofinal cutoff | For every `q∈(1/2,1)` and `ε∈(0,q/100)`, choose fixed `δ>0`, `C>0`, then find arbitrarily late `U` on which the bound holds for **every** `u∈[U,(1+δ)U]`. The smaller-volume form similarly chooses `δ` before the cofinal height quantifier. |
| Gaussian prime-only window | For the separate `QuarticModel.K` target: for every `θ∈(1/2,1)`, choose fixed `δ>0`, `C≥0`; for every `Y₀`, find `Y≥Y₀` such that the ramp bound holds for all `y∈[Y,Y^(1+δ)]`. |

The two fields and their windows are not interchangeable. A finite-height certificate, a local band, or an algebraic character adapter does not fill an all-height/cofinal input merely by being verified. The exact declarations, source pins and quantifier text are retained in the JSON's `broaderAnalyticConnections`, copied from the existing map. [Broader map and source links](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/1fb0057206383cd84297a98b2cd80655ae3023f1/docs/proofs/theta-lift-reinforcement-map.md)

## 6. Completed bridge and next decisions

| Workflow | Published source | Result or next decision |
|---|---|---|
| [Finite-idele bridge 47645204731](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645204731) | `baa7784727ebf8c3e2560d4d04a4349331ef53f8` | **Accepted:** thirteen declaration targets and exact-root replay; full Hecke/topological realization remains separate. |
| [Spectral application continuation 47645913062](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062) | `c5bbff4f44405150c8f041d274a9f7a1b1caa79f` | 838/838 modules and all three fresh root replays passed; the full declaration auditor hit its interpreter memory threshold. The nineteen-target graph and actual imported-RH positive control remain required. |
| [Conditional Dottie 47644625153](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644625153) | `b3aea1e25d4c18ac8e3b58f6c3ccc9d0488727bf` | **Accepted:** all ten targets and exact-root replay, with explicit finite-height inputs retained. |
| [Hu continuation 47644302412](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644302412) | `bdf089653059697660553312327173ffc680f8df` | Completed with a Lean memory-limit failure before relocated-proof replay; no reusable candidate or provider. |
| [Axiom continuation 47644316753](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753) | `570d4a570abc34ec38b1d79c7d9818ec9fc4f7e7` | Independent candidate replay **passed**. Both exact interface comparisons still mismatch; summary failed for that existing reason. No provider issued. |
| [Axiom component retry 47648330927](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927) | `fc7ce377f654eac6d903624aac3d062375a41a4f` | **Diagnostics completed:** five matches, three mismatches and witnesses 0, 1 and 6. Native-interface/provider acceptance remains false. |
| [Hu memory repair 47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879) | `4e7285406df51c81dd7ee9b640ee03771d2f8767` | Completed full kernel replay and original identity gates, saved complete candidate, and passed fresh independent candidate replay. Exact native target genuinely mismatches; no provider accepted or reduced whole-process RSS claim. |

The first Dottie attempt reached its new source and rejected two proposition-valued `def` declarations under `warningAsError`; the retry changes their declaration kind to `theorem`, and makes the same correction in the unselected integration input. The initial Hu/Axiom attempts stopped in their cheap Lean smoke because `matches` was used as a local identifier; their retries rename it `isExact`. Those smoke failures occurred before export downloads or heavy transport. These corrections do not supply any mathematical premise or weaken the gates.

Once Hu issues an accepted native provider, resume the original Dottie FiniteClass/Height31/Complete stages using authenticated completed work. Until then, the independent conditional bridge gives a useful integration verdict without rebuilding the known failing provider. For theta, the finite-idele algebraic stage is now accepted; the next connection is the missing topological, full-idele and conjugation realization. For AxiomMath, use the isolated comparison evidence to choose an exact interface repair rather than repeat an undiagnosed full replay.

The theorem-source checkout is `388230f992d2b49255e26b648716bc497be9a781`, with Lean `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and GRH `72fead102f663d5c7a407964a13dc0cf9d977207`. New adapter/driver commits are listed separately above. No Lean execution was performed locally for this map.

### Historical queue observations

At the earlier observation, Hu and Axiom continuation jobs were still running after their smoke/input gates. They have now completed: Hu stopped at its memory limit before relocated-proof replay, and Axiom's independent candidate replay passed while the interface mismatches kept its summary red. The first attempts stopped before expensive export work on a reserved identifier and are retained as smoke failures.

Dottie run 47643811021 failed only on two proposition-valued declarations using `def`; after their correction to `theorem`, run 47644245457 rejected a redundant `change` tactic. Commit `b3aea1e25d4c18ac8e3b58f6c3ccc9d0488727bf` removes that tactic and passed in 47644625153. These repairs leave the stated premises and proof obligations intact.

The initial finite-idele job failed under `warningAsError` at source line 56: `simp already closes the goal`. All 20 additional library modules compiled. The repair uses plain `simp` and extends checkpoint selection to the saved finite-idele libraries, retaining source/options/import/object/dependency-closure checks and fresh adapter/audit/replay gates. Retry 47645204731 at `baa7784727ebf8c3e2560d4d04a4349331ef53f8` passed all three jobs. Its finite-idele acceptance is documented above; the twelve checkpoint tests also passed.

The spectral application-control job exhausted the 170-minute budget after 510 of 838 modules. `Lib.GaloisRep.BaseChange.BaseChangeEigenchar` was the next incomplete module; the actual application graph was not reached. [Application-only continuation 47645913062](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062) is running. The separate original core workflow matrix is not dispatched; the continuation still requires its own fresh root replays and complete graph/control gates. Existing abstract/concrete theta receipts and the spectral core receipt remain valid within their scopes.

The approximate 11:45 UTC queue observation found the theta, Hu and AxiomMath continuations active, with no queued workflow and the spectral continuation then still being prepared. Theta subsequently completed successfully and spectral continuation 47645913062 was published. This is a historical queue observation, not a replacement census.

### Application continuation and bounded work

[The published application continuation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062) at `c5bbff4f44405150c8f041d274a9f7a1b1caa79f` reuses eligible work from the original application attempt. Its 486,442,404-byte input artifact `15984611450` is bound by SHA-256 `b627d361da627a985bec2f5f6a152846f6404e8b5d2ae8d281a15c3e1e48aaaa` and preserved for 30 days before long compilation. The plan has 510 cached and 328 remaining modules, with each recovered entry still subject to fresh source and dependency validation. The command and job budgets are 300 and 360 minutes.

The continuation retains all three fresh root replays, the complete nineteen-target private dependency graph, and the actual imported-RH application positive control. Twenty-six integrity/rejection tests and nineteen static checks passed before publication. These preparation checks do not replace the hosted application acceptance. Its workflow excludes the old core matrix, while the already accepted eighteen-target core receipt remains separately recorded.

As of 11:51:46 UTC on 6 December, [spectral smoke job 146070682742](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062/job/146070682742) had passed all 26 hosted Python fixtures/source gates and the Lean auditor smoke. [Main job 146070809038](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062/job/146070809038) had authenticated the input and preserved it for 30 days; remaining compilation, fresh root replays and the actual application audit were running. No new application acceptance is recorded.

The prior application timeout is supported by [retained evidence and scope](../../verification/bridge-status-20261206/evidence/spectral-application-timeout/README.md) and [artifact/file provenance](../../verification/bridge-status-20261206/evidence/spectral-application-timeout/provenance.json). Exact original failure/manifest/resource bytes and labelled record/job-log excerpts establish exit 124 after 170 minutes, 510/838 completed modules, and no application positive-control or final-root acceptance.

The latest AxiomMath interface result is retained with [exact artifact/file provenance](../../verification/bridge-status-20261206/evidence/axiom-continuation-interface/provenance.json), both [main](../../verification/bridge-status-20261206/evidence/axiom-continuation-interface/main/comparison.json) and [quantitative](../../verification/bridge-status-20261206/evidence/axiom-continuation-interface/quantitative/comparison.json) comparison records, and a [bounded next obligation](../../verification/bridge-status-20261206/evidence/axiom-continuation-interface/next-obligation.md). The earlier printed reports exposed the archived/native derivative chain and syntactically different complex topology expressions. The completed component probe now checks the two actual-root topology terms equal; their syntactic difference is not a mismatch at those positions. The three derivative declaration types match while their definition values mismatch. The omitted frontier remains uninspected, and no sole cause or small repair is established. No unchanged full-transport rerun is queued.

### Subsequent queue annotation: AxiomMath component probe

After the [published map snapshot](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/584b84b587e813dfe8713d14477b0ed34858dacb), [run 47648133174](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648133174) was queued on PR 183 at `29ef289a01b975ed73010ec0649b3b673e8f68b0`. It examines the exact topology terms derived from the authenticated theorem roots and the archived/native differentiability components identified by the completed mismatch. This is an additional diagnostic task; the theorem nodes and dependency edges above remain unchanged.

The probe follows at most **seven definition pairs across two prerequisite levels**, performs at most **sixteen fresh comparisons with 75-second limits**, and permits **three separately kernel-checked equality attempts**. It reuses the authenticated candidate and recorded root-expression hashes. It does not repeat the original transport or independent replay; separate workflow paths and concurrency leave the running jobs untouched.

Eighteen Python tests, static checks and independent review passed before publication. The first actual Lean check was the cheap hosted smoke; its initial rejection and repaired success are recorded below. Every output retains `accepted: false`, `providerIssued: false`, `priorRootObligationDischarged: false` and `fullNativeInterfaceProved: false`. Completed component results narrow the next inspection; they do not discharge the prior complete native-interface requirement.

The initial component-probe run 47648133174 failed only in the cheap Lean smoke: `ComponentProbe.lean` used the reserved pattern binder `prefix` at lines 59–60. The heavy job was skipped and no candidate was downloaded. [Retry 47648330927](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927) completed its diagnostics at `fc7ce377f654eac6d903624aac3d062375a41a4f`. Only the two reserved pattern binder names and their references changed to `parentName`; the scope, statements, comparisons, budgets and acceptance restrictions remain unchanged. Its [cheap smoke job 146078378433](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927/job/146078378433) **passed all 18 hosted fixtures, the protected source gate and full Lean driver elaboration**. [Main job 146078517273](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927/job/146078517273) subsequently completed all eight comparisons and three witnesses; the dated handoff update records their exact scope. Native-interface acceptance remains false.

## Historical completed outcomes and failure notifications

The latest failure-email review separates the run conclusions from their individual proof stages:

| Run or job | What finished | Meaning of the red result |
|---|---|---|
| [Hu 47644302412](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644302412) | Helper/anchor checks, twelve selection passes, selected layout and raw statement output. | Lean hit `-M13000` after 32:10.93, before relocated-proof replay. No candidate or provider was produced. |
| [Axiom independent replay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724119) | Exact saved candidate replay passed, exit 0, in 1,470.55 seconds. | This job succeeded. The native-interface comparisons are separate. |
| [Axiom final summary](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146073122706) | Combined the successful replay with the two completed interface mismatches. | The summary failed on those already reported mismatches; it does not represent a second replay failure. |

Hu's peak resident memory was 13,312,452 KiB. The saved phase label still says closure selection, but the selected-layout and raw-statement files show that selection completed. The absent replay-start checkpoint and source order place the stop in preparation before the transported proof's replay; the precise final allocation is not logged. The authenticated objects archive contains the stable challenge objects and authenticated input record, with **no Hu candidate or provider**. [Exact Hu evidence and limits](../../verification/bridge-status-20261206/evidence/hu-continuation-final/README.md), [provenance](../../verification/bridge-status-20261206/evidence/hu-continuation-final/provenance.json)

Axiom's fresh log identifies `AxiomDedekindTransportedCandidate` and exits zero. The 113,343 declaration count comes from the original authenticated checkpoint; the fresh log does not print a count. The combined receipt records replay success and failed interface/overall gates. Both root axiom lists are still standard three; the false combined interface-and-axiom flag is caused by the statement mismatches. [Replay and summary evidence](../../verification/bridge-status-20261206/evidence/axiom-continuation-replay/README.md), [provenance](../../verification/bridge-status-20261206/evidence/axiom-continuation-replay/provenance.json)

At that earlier observation, spectral continuation 47645913062 and component probe 47648330927 were still running. The dated handoff update supersedes that queue state: the component probe is complete and Hu memory repair 47652015879 has started after successful smoke. Existing accepted components retain their scope.

