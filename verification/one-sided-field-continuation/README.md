# Fresh source verdict for the existing one-sided field attempt

This lane rebuilds every one of the original 945 ERH/GRH dependencies before
compiling PR #179's complete, unchanged `OneSidedFieldClosure.lean`. It has no
input option for old project objects or dependency checkpoints.

The attempt is pinned to PR head `ad3a3d72eae88eed7826c0e63edd4f48dbed147c`,
source SHA-256
`4c172673640b3f639cb584ee5a9f39d4d2c2acd0eb641051846d1f81bf2d50bc`.
Its weak-star premise, all intermediate statements, Gaussian epsilon bound,
and final hypothesis-free quartic tactic attempt remain unchanged.

## Source and environment identity

Dependency sources and their original owner configuration come from
`388230f992d2b49255e26b648716bc497be9a781`. The driver checks all three original
configuration hashes before running Lean. The runtime is official Lean 4.35.0,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and GRH
`72fead102f663d5c7a407964a13dc0cf9d977207`.

The source builder and checkpoint packer are byte-pinned at main snapshot
`861e578f6a6584245425b1e1c5578b3846d94d8d`; their bytes are the same as the
earlier accepted spectral helper snapshot. Only the source owner, compiler,
replay and diagnostic packaging functions are used. The old setup method,
package-cache download, checkpoint authentication and checkpoint restore paths
are not executed.

An explicit setup calls
`verification/full-rebuild/environment.py::verify_fresh_environment` to verify
the foundation built from source by this same workflow run and attempt. Its
receipt hash must equal the producing job's
`EXPECTED_FOUNDATION_RECEIPT_SHA256`. The complete dependency object inventory,
source inventory, package revisions, configuration, compiler and campaign
identity are checked before constructing `LEAN_PATH`. The foundation contains
no compiled GRH modules. This lane builds those from source along with ERH.

The full 945-module source-hash map must match the original cancelled run's
authenticated plan, normalized with sorted JSON keys and compact separators.
Its digest is
`217d10306522f21a7f1aa5c7a9b381d6e4e5dda92bf8a4a930275fa1b30e8008`.
The originating run was `47595082627`, artifact `15975461218`, ZIP SHA-256
`bd583899db0194c5d0df51dfb2cc7ff66ddcbc214134444524369442436da56d`.
That original run stopped at dependency 753/945 and never compiled the final
one-file attempt.

## Exact hosted command

The common campaign workflow supplies `changes`, the immutable `helpers`
checkout, the original `audited` source checkout, and the downloaded foundation:

```sh
python3 changes/verification/one-sided-field-continuation/resume.py \
  --repo "$GITHUB_WORKSPACE/audited" \
  --changes "$GITHUB_WORKSPACE/changes" \
  --helpers "$GITHUB_WORKSPACE/helpers" \
  --fresh-environment "$RUNNER_TEMP/foundation/foundation-receipt.json" \
  --dependency-objects "$RUNNER_TEMP/foundation/dependency-objects" \
  --evidence "$RUNNER_TEMP/one-sided-exact-evidence" \
  --objects "$RUNNER_TEMP/one-sided-exact-objects" \
  --new-checkpoint "$RUNNER_TEMP/one-sided-new-checkpoint"
```

`GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`, `GITHUB_SHA` and the expected foundation
receipt digest come from the current hosted campaign. No local Lean execution
is permitted. Python-only preflight and tests need no compiler.

## Result and failure retention

Every completed dependency updates the source/object build record and progress
counter. Only after all 945 original modules compile does the unchanged target
run with its original compiler options. Its exact compiler exit, raw log and
resource report are preserved. A compiler failure remains a failure; printed
intermediate axiom reports alone are not promoted to separately accepted proofs.

Acceptance requires successful compilation of the whole source, exactly the ten
named theorem axiom reports using only the standard axioms, and a fresh named
exact-object replay. Any emitted target object from an incomplete or failed
check is retained explicitly as quarantined evidence.

The runner and a separate unconditional `--retain` step preserve completed
fresh dependency records and objects for diagnosis. These diagnostic archives
carry no theorem acceptance and this workflow never restores them: another
fresh-source validation requires another complete fresh build. The earlier
prepared accelerated continuation was not published and is not the validation
path used here.

The previous run's 752 completed compilation resource reports total
10,694.6 seconds (about 2 h 58 min). A comparable full serial 945-module pass
should be budgeted around four hours, plus foundation preparation and the final
compiler/replay checks. The campaign assigns 300 minutes to this lane's build
and reserves additional time for evidence retention and upload.
