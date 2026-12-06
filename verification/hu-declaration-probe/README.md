# Hu declaration boundary diagnostic

This diagnostic follows the completed native-interface mismatch in run
[47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879),
job `146090129672`, source `4e7285406df51c81dd7ee9b640ee03771d2f8767`.
The original full kernel replay, root/helper/auxiliary/anchor identities and
later independent `HuTransportedCandidate` replay remain recorded results.
The unchanged native target `HeckeSevenEighths.heckeL_zeroFreeStatement` did
not match. No native provider was issued.

## Authenticated input

The only large input is the saved, explicitly unaccepted candidate artifact
`15995084375` from that run. Its ZIP is `760265548` bytes with SHA256
`47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2`.
The original sealed manifest SHA256 is
`7674f160790091348673335821d4997fc119e613bba55b7d0f1b6a5f6a7a41d3`;
`HuTransportedCandidate.olean` is
`89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22`.

`candidate_inputs.py` requires the exact repository, commit, run, attempt,
workflow, artifact identity, digest, byte count, checkpoint counts and manifest.
It calls the unchanged original `hygiene_checkpoint.verify` after authenticating
its source, the native target, original driver, replay checker, provider gate,
and configuration files. The original checkpoint snapshot is never rewritten:
its `independentReplayCompleted=false` predates the independently retained later
successful replay. The checkpoint has 139353 selected originals and 139392
saved declarations, including required support declarations.

The targeted workflow retains the exact authenticated ZIP and download receipt
before diagnosis. A separate small smoke job runs first, compiles the complete
new driver using pinned Lean 4.35, checks actual built-in inductive/constructor/
recursor kinds, and binds the driver SHA256 passed to the diagnostic. No project
dependencies or candidate are downloaded before this smoke succeeds.

## Observed import prerequisite and repair

The first declaration workflow,
[run 47690361385](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47690361385),
source `6de3a667d6d4f91d6fe0a831346d5736c1135957`, passed its hosted driver
smoke and authenticated and preserved the candidate. Main job `146211345094`
then stopped during discovery, before any component comparison, because
`Mathlib.LinearAlgebra.Matrix.Determinant.Misc.olean` was absent. The process
exited 1 after 1.918414748999993 seconds without timing out. This is an import
prerequisite failure; it supplies no new mathematical verdict.

The retained diagnostic artifact is `16005375284`, 79488 bytes, ZIP SHA256
`ffa2e35c303a330994fcfc0d134f14e0b9ddaaea6a8ca283e99c967f5f362855`.
Its exact `discover.log` SHA256 is
`4c3f74e61eebf11a3dd7f2d09c310ee466b360b6756166df71b4090ac909d096`.

The saved repaired driver at SHA256
`a597b23c4ad999389109fdd9f13113e19029cfa5831e4f4ac878a5db7eb5e44c`
calls `nativeEnvironment true` in `prepareReplay`; that environment imports
`HeckeStableChallenge` and the `Mathlib` umbrella. The authenticated original
`run-native-provider.sh`, SHA256
`2068bcc4a0ba903d3d254e4e045d8cb6641649685aaf416c08a29037f3ce11d3`,
already restores `lake exe cache get Mathlib` for this native-proof mode.
The original source/configuration pins and sealed manifest establish these
import roots before any diagnostic runs.

The follow-up workflow now restores that same complete pinned Mathlib cache
and requires `Mathlib.olean` to exist. The authenticated challenge object is
still supplied separately. This fixes the candidate's actual import base;
it does not append individual missing modules after each failure. The Lean
diagnostic driver, comparison bounds, statements and original proof/provider
gates are unchanged. Follow-up hosted results remain to be observed.

## Bounded observations

The driver imports the authenticated candidate and native challenge with private
imports enabled. It records the exact root expressions and checks their hashes
against the prior completed mismatch. It inspects these four declaration pairs:

- `DifferentiableOn`
- `DifferentiableWithinAt`
- `HasFDerivWithinAt`
- `HasFDerivAtFilter`

For each native and `HuArchived` declaration, the report records actual kernel
kind, owner, universe parameters, full type, full body when present, safety and
partiality, and direct type/body constant names. An inductive declaration also
retains every actual constructor and its recursor, including complete types,
constructor metadata and reduction-rule right hand sides. An omitted body
comparison never substitutes for inspecting the declaration's actual kind.
This is a bounded frontier inspection, not a complete transitive graph claim.

The two topology arguments are extracted directly from the one actual
`DifferentiableOn` application in each root type; no expressions are guessed.
Fresh processes compare these arguments, the four declaration types, and only
safe total definition/opaque bodies. At most ten comparisons run, with
`-M12000` and 120 seconds per process; discovery has 180 seconds. Up to three
completed matches may receive separate, kernel-checked equality witnesses.
These witnesses are diagnostic declarations only; no provider object is saved.

Successful component equality, an ordinary axiom scan, or a green diagnostic
job does not prove the whole native interface. A completed false comparison is
a genuine mismatch. Kernel errors, process errors and resource/time limits are
recorded separately with no Boolean mathematical verdict. Every report says
`accepted=false` and `providerIssued=false`; no original gate is changed and no
full transport or already failed whole-root comparison is rerun.

## Scope and next obligation

The original native goal quantifies over number fields and their unitary Hecke
characters and includes the exact continuation, pole, coefficient and Re(s)>7/8
zero-free conditions. This diagnostic supplies no replacement mathematical
premise and proves no unconditional ERH statement. A compatibility theorem is
justified only after inspecting the actual declarations; any such theorem must
preserve their exact quantifiers and be checked separately before the original
provider gates can be satisfied.

The isolated workflow triggers only on this new directory or its own workflow
file on `audit/hu-native-hygiene-*`. It does not dispatch the full Hu transport.
All Lean compilation, import diagnostics and equality checks run on GitHub.
