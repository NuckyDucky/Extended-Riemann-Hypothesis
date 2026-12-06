# Continue the spectral application audit

The [original application job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749004) exhausted its **170-minute execution budget** after completing 510 of 838 selected source modules. Its last completed module was `Lib.GaloisRep.BaseChange.BaseChangeLevel`; compilation of `Lib.GaloisRep.BaseChange.BaseChangeEigenchar` was interrupted. The application theorem, the final root replays, and the complete application dependency audit had not yet run. This failure supplies no mathematical counterexample or Lean proof rejection.

The separate [core job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749005) passed. This continuation does not launch or rebuild that separate job. It uses completed compilation from the failed application's own checkpoint, and still repeats all root replays and the full dependency audit required for application acceptance.

## Fixed inputs

| Input | Exact identity |
| --- | --- |
| Original audit commit | [`1a7f794b8a5cac8a31b92d4314e088ee5bd789b2`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/1a7f794b8a5cac8a31b92d4314e088ee5bd789b2) |
| Theorem source commit | `388230f992d2b49255e26b648716bc497be9a781` |
| Original workflow run | `47627313172`, attempt 1 |
| Completed-object artifact | `15984611450` |
| Original archive bytes | `486442404` |
| Original archive SHA-256 | `b627d361da627a985bec2f5f6a152846f6404e8b5d2ae8d281a15c3e1e48aaaa` |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (4.35.0) |
| Mathlib commit | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| GRH source commit | `72fead102f663d5c7a407964a13dc0cf9d977207` |

`checkpoint_inputs.py` pins the exact repository, run attempt, branch, event, workflow, commit, artifact identity, byte count, ZIP digest, and metadata digests. It authenticates the ZIP and preserves the original incomplete status. Its receipt explicitly says that no theorem has been accepted. The original archive and this receipt are uploaded with 30-day retention **before the long continuation starts**. The original three-day checkpoint expires on December 9, 2026 at 11:10:34 UTC; preserving it promptly avoids losing the completed work.

## What is reused

Only a completed module whose original record passes every current-input check is restored. These checks include the theorem checkout, exact compiler and package pins, unchanged package configuration, current source bytes, source owner, full import list, every compiler option, completed transitive project dependencies, and object hashes. Absolute filesystem locations may differ between runners; compiler flags and their values must agree.

The object directory starts empty. Unrecorded outputs from the interrupted module are ignored. Main, private, and server objects must agree with the completed record; unexpected unrecorded proof-object siblings fail validation. Historical IR sidecars, if present, are bound by the authenticated whole archive, then explicitly hashed into new records. No historical axiom, target acceptance, or replay receipt is restored.

The inspected checkpoint contains 510 completed records, leaving 328 uncompleted modules. The fresh restore report is authoritative: it records the number actually eligible for reuse and the remaining source order. A mismatching source or object fails validation. An incomplete transitive dependency closure is excluded. New adapter modules are always rebuilt.

## What must still pass

The continuation inherits the exact original `SpectralBuild.run`, owner resolution, smoke compilation, and replay implementations. SHA-256 gates protect the original builder, shared compiler/replay code, Lean auditor, and audit runner. There is no alternate acceptance implementation.

1. Compile every remaining module from the same pinned source closure.
2. Independently replay all three exact root objects in this run: `SuperZeta.UnitSpectrum`, `SuperZeta.MellinRootPeeling`, and `SpectralDirichletApplication`.
3. Run the unchanged auditor over all 18 core declarations **and** the actual application theorem `AlpogeSuperZeta.spectral_contact_on_quarter_line`. This requires the complete transitive proof/type graph, including private bodies, and the original actual imported-RH positive control.
4. Receive the original application's accepted receipt, including `actualApplicationPositiveControlChecked: true`, and confirm that the pinned project configuration did not change.

Restoring a compiled core root does not satisfy step 2. The original replay loop still executes for each root, and historical replay hashes are removed from restored records. Compilation reuse does not determine whether the dependency audit passes.

## Workflow and failure behavior

The separate `spectral-provenance-continuation.yml` workflow triggers only for its own workflow file and `verification/spectral-provenance-continuation/**` on `audit/spectral-provenance-*` branches. Publishing only these new files does not match the old full matrix workflow's paths. There is one application job after the cheap Python/source-integrity and Lean-only auditor smoke gate.

The continuation has a 300-minute command limit within a 360-minute job budget. A later timeout or proof failure keeps the job red. It preserves diagnostics and packages only the completed, hash-verified dependency records for 30 days. The checkpoint's `acceptedTheoremClaim` remains false even if the same run separately produces a successful final audit receipt. A future attempt must explicitly authenticate any new checkpoint; this first continuation is deliberately fixed to the inspected original artifact.

Pure-Python fixtures test wrong run identities, changed inputs, incomplete dependency closure, stale replay metadata, object corruption, credential stripping, and the requirement that replay/audit acceptance methods remain inherited. These fixtures do not run Lean or claim that pending mathematics has been verified.
