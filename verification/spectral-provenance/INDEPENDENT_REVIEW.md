# Independent source review of the spectral dependency audit

**Verdict:** the audit design is suitable for the stated declaration-level question. No source-level accept-on-error path or false universal independence claim was found. It has not been executed or compiled in this review.

The review inspected the metaprogram, runner, README, relevant mathematical target sources, and the pinned Lean definitions governing declaration values, axiom collection, and private import visibility.

## Findings

- The dependency graph follows constants in declaration types and proof/definition/opaque values. Constructor dependencies and recursor reduction expressions are also traversed. A missing checked declaration causes failure rather than silently truncating the graph.
- The legacy driver and every effective import's `importAll` flag are checked. At the reviewed Lean revision, this loads transitive private data, including theorem bodies. Target declarations must have theorem information rather than an axiom placeholder.
- Core targets reject the recorded RH/GRH theorem and proposition boundary. The actual application mode additionally requires paths to both `ERH.StableCompactDirichlet.zeros_on_line` and `LFunction_eq_zero_re`. A core-only pass is correctly distinguished from executing that positive control.
- Reachable axioms are collected from the traversed graph, restricted to the standard three, and compared with Lean's separately collected axiom set. This does not confuse a clean axiom list with independence from proved imported theorems.
- Full target types, kernel type expressions, selected mathematical definitions, boundary declarations, owning modules, and labeled graph edges are emitted. This makes actual hypotheses inspectable.
- Compilation failure, failed target policy, wrong target coverage, missing success output, or a reused acceptance/report path prevents acceptance. A mathematical-policy failure preserves its JSON evidence before raising an error.

## Scope that must remain explicit

The blacklist is a named and reviewable boundary. Absence of those references does not prove universal semantic independence from every possible reformulation of RH. A differently written equivalent hypothesis would need semantic review or an expanded boundary. The README and acceptance scope currently state this limitation correctly.

The runner verifies selected reviewed source blobs and records its search path, but it does not itself authenticate the correspondence between every supplied project `.olean` file and that source tree. It explicitly requires an already prepared dependency environment and makes no independent kernel-replay claim. Therefore exact-source attribution must be supplied by the surrounding build/provenance process; copying an optional provenance JSON alone is not validation of its contents.

No fresh dependency-audit pass, source-build pass, or kernel replay is claimed here.

## Reviewed file identities

| File | SHA-256 |
|---|---|
| `SpectralDependencyAudit.lean` | `5427f6f96f06d52a40c463e1c4e99be8f487d6fa49f97595f84182cdfb5e9022` |
| `run_spectral_audit.py` | `7729f9b0e294e9f994208450455cf0a1ec24bc68b82eabc54b8ff42bc4209ded` |


## Final orchestration review

The separate GitHub wrapper and workflow were subsequently reviewed. They close the source/object attribution requirement above: the proof checkout must have the fixed audited HEAD; owners come from that checkout's root Lake configuration; selected dependencies are compiled serially into a fresh object directory; source hashes, arguments, imports and produced object hashes are recorded; each requested proof root is independently replayed before a dependency-build acceptance receipt is issued. That receipt is then supplied to the declaration auditor, whose success is required before final acceptance.

The pinned `ReplayOne.lean` was fetched independently at the audited commit (Git blob `d249de06f4b3ee7bf6070750512d3486ef8ac9ff`). It compares the resolved root object's real path with the expected freshly built path before `replayFromImports`, and prints the checked marker only after that call returns.

The smoke compilation occurs before project closure planning or builds. The wrapper overrides reinforcement setup, so its reuse of the serial builder does not invoke weighted-source preparation or a Hu provider job. Core and actual-application modes run in independent matrix jobs with `fail-fast: false`, separate artifacts and mode-specific acceptance. The audit branch must include the reused `verification/dottie-certificate-reinforcement/run_audit.py` at its existing relative path.

**Orchestration verdict:** no static blocker found. Actual compilation, replay and dependency audit remain pending GitHub execution.

| Additional file | SHA-256 |
|---|---|
| `build_and_audit.py` | `215db8c623b9e09a097789bcbf832531d79caca0faca219e61a4d3bd303837ae` |
| `spectral-provenance.yml` | `61b152ec0d02e4c8b92302b6eb4f65bf0ea1202de1b72d713a1bb061655bbd38` |

## GitHub smoke failure and targeted repair

Run [47617644868](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47617644868) stopped in the early auditor smoke compilation before compiling the requested mathematical source closure. The compiler reported that `Lean.Options.setNat` is unavailable in the pinned Lean 4.35.0 API. No declaration-graph result or proof-root acceptance was issued.

The pretty-print option call now uses `Options.set` with `(160 : Nat)`, matching [the pinned Lean definition](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Data/Options.lean#L68). The dependency traversal, target list, axiom policy, and proof sources are unchanged. The repaired auditor SHA-256 is `dbaf779d105be211b6370c95484a18f4aa4de7310b98eecfce5ea7665f24998e`. A fresh GitHub run must still pass smoke compilation, source builds, root replay, and dependency inspection before acceptance.

## Pinned compact source-owner correction

While integrating the character bridge, source review found that the shared serial builder omitted the upstream package's `src` directory. The [pinned GRH Lake configuration](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/lakefile.toml) declares `srcDir = "src"`. The owner resolver now reads that configuration, uses its source directory, preserves the declared Lean options (including dotted TOML keys), and records the configuration hash and arguments. An explicit upstream thread-stack argument is honored; the builder's default applies only when none is supplied. CPU-thread and memory ceilings remain recorded per process.

A pure-Python source-owner fixture verified the actual directory shape, option flattening and rejection of a missing source. This is an orchestration repair, not a new mathematical acceptance. The character runner and the rerun of this spectral audit use the corrected shared builder.
