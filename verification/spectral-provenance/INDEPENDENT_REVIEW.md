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
