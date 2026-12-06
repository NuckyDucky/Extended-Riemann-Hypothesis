# Hu replay: repair the memory lifetime before changing the mathematics

This is a resource repair for the original Hu proof transport. It preserves the original selection, exact theorem and proof identity checks, native public statement, permitted axioms, independent replays, and provider issuance requirements. A completed hosted run is still required. Source review and small fixtures do not establish that the full proof fits the runner's memory or matches the native statement.

## The observed failure

[Run 47644302412](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644302412), at [`bdf089653059697660553312327173ffc680f8df`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/bdf089653059697660553312327173ffc680f8df), stopped with `excessive memory consumption detected at 'interpreter'`. The transport process used a peak of **13,312,452 KiB** and exited after **32 minutes 10.93 seconds**, under the existing `-M13000` limit.

The run parsed 255,014 original declarations and selected 139,353 declarations with 139,392 names marked for relocation. Its helper and anchor checks and 12 closure passes had completed. The selected-layout and original-statement diagnostics were present. The `kernel-replay-started` checkpoint was absent. The source interval after the last completed diagnostics constructs the relocated declaration map; the old code retained the full original export throughout that construction.

The original small evidence artifact is **15987235730**, 251,385 bytes, SHA-256 `464a854b50880bc8d567c70955f013d490d40e4b94f5f226f1bcc2855527186b`. The object artifact **15986553471**, 37,118 bytes, SHA-256 `c21046fa89f355b484bfd5ca1db14f832f039298e171d8e5ae31aa7b50cad23f`, contains the native challenge and its companions. It contains no `HuTransportedCandidate` object. This repair therefore starts from the authenticated original proof inputs; there is no completed Hu candidate from that run to resume.

## The memory change

The updated driver places full-export preparation behind a non-inlined function boundary. It computes the same dependency closure and retains a small capsule containing the exact original `ConstantInfo` values needed after replay:

- the actual public root theorem, including its original type and proof;
- all four checked helper definitions;
- all three explicit coefficient proofs;
- every original declaration found by the existing dynamic `isHelperProof` predicate;
- all four original instance anchors.

The capsule checks and records its exact name set and dynamic helper-proof coverage while the complete original archive is available. Layout and raw original-statement diagnostics also run before the archive is released. The preparation result is immediately destructured, so an enclosing structure does not continue to own the original selected map.

Relocation then retains an array of names only. For each original key it retrieves the declaration, erases that source-map entry, applies the unchanged relocation function, checks the existing native/renamed collision conditions, and inserts the relocated declaration. It checks the final exact selected count and requires the remaining original map to be empty. It does not retain an array of the original declaration values.

The full archive, closure indexes, and duplicated selected-map ownership can therefore leave scope before the relocated map grows. The selected map shrinks as the new map grows. These are concrete source-level lifetime changes. Whether they reduce the hosted process's peak enough remains an empirical question. The memory limit stays at `-M13000` so that the new measurements answer that question.

The kernel still receives the entire selected relocated map in the original single `Kernel.Environment.replay` call. This patch does not partition a proof into independently trusted chunks. Lean's existing dependency ordering, mutual-inductive handling, and postponed constructor/recursor checks remain in place.

## Gates that remain unchanged

`prepare_control.py` authenticates all 13 original control files against their exact hashes at the failed run's commit. It also authenticates the original `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` bytes before setup. It compares the actual old/new source regions to require:

| Boundary | Preserved requirement |
|---|---|
| Original input | The original export and earlier receipt ZIPs are recovered and authenticated by the unchanged input/native gates. |
| Native environment | The pinned Lean 4.35 compiler, exact Mathlib revision, original imports and native challenge remain the same. |
| Helper and anchor preparation | Original helper universes, types, bodies, auxiliary proofs, ownership, anchors, and constructor compatibility checks remain unchanged. |
| Dependency selection | The same full original archive, target roots, forced names, checked support and closure algorithm determine the selected set. |
| Kernel replay | The existing complete-map `env.toKernelEnv.replay renamed` call remains unchanged. |
| Original identity | Post-replay anchor/helper checks and exact renamed original root type **and proof body** identity remain required. |
| Quarantined checkpoint | A separately named candidate is saved only after kernel replay and original identity/helper/anchor checks. Its acceptance flags remain false. |
| Native theorem | The existing exact stable-statement comparison distinguishes a completed match, a completed mismatch, and a kernel comparison error. Only a match can advance. |
| Axioms | The original allowed-axiom check remains required. |
| Accepted provider | The original native proof object replay, entry compilation, entry independent replay and unchanged `native_gate.py issue` remain required. |

The effective control directory is created outside the Git checkout. Every original file is copied unchanged except `HuNativeReplay.lean`. Both the original and effective hashes and paths are recorded. The original provider script and gate use their own effective directory, so any eventual provider receipt records the actual repaired driver hash. The unchanged Git-tracked `verification/hu-native` files remain available for inspection.

## Hosted checks and evidence

The [isolated workflow](../../.github/workflows/hu-memory-repair.yml) first runs a cheap job with no original export download. It checks Python rejection fixtures, elaborates the full Lean driver with warnings treated as errors, and runs a small Lean fixture with two definitions linked by a real dependency. The fixture compares exact output with the original relocation function, kernel-replays the result, and exercises count and collision rejection. Only a successful cheap job releases the expensive replay job.

The replay job records RSS/high-water observations before and after parsing, after native imports and selection, after the preparation boundary, every 4,096 relocated declarations, and around kernel replay. It streams exact selected/moved name snapshots. Their recorded order follows the map/set iteration order; they are not asserted to be a sorted, canonical representation across runs.

After the attempt, `preserve_progress.py` hashes these observations and verifies unique name counts against the captured selection counts. If a candidate exists, it also joins those counts to the candidate checkpoint and copies the evidence into quarantine before the unchanged original candidate sealer. These observations always remain `accepted: false`. A partial relocated map, resource measurement or name list is not a resumable proof object.

The candidate is uploaded immediately after sealing, before optional fresh-process type diagnosis and independent candidate replay. Those optional checks never issue a provider. Final uploads retain raw diagnostics, original failures, source provenance and any emitted objects. All artifacts request 30-day retention.

The expensive job has a 360-minute ceiling. Its explicitly bounded steps total 347 minutes, including the 180-minute original provider attempt, optional 22-minute inspection and 92-minute candidate replay, and all retention steps. The remaining 13 minutes cover checkout and runner overhead. Individual candidate processes keep their existing 20/90-minute limits and termination grace. A later job timeout cannot retroactively turn a partial result into an accepted provider.

The workflow triggers only on its new workflow path and `verification/hu-memory-repair/**`, with its own concurrency group. Publishing this patch does not alter the older Hu workflow's watched paths.

## Reading the next result

The first useful question is whether relocation completes with the exact selected count and a lower measured peak. If it does, the next question is whether the unchanged full kernel replay completes. Only then can the exact native statement and remaining acceptance gates decide the proof's status. A later mismatch would be a distinct result from the observed allocation failure. Each checkpoint now makes that distinction explicit.

No local Lean execution is used to validate this patch. The hosted smoke and full replay provide the compiler and kernel evidence.
