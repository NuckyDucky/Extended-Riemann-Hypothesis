# Exact AxiomMath component diagnostics

The [completed interface check](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724049) returned an actual kernel definitional mismatch for both transported roots, with the standard three axioms. Both comparisons completed in about 21 seconds. This probe inspects the concrete definition and topology boundaries exposed by that result.

It reuses the existing authenticated candidate. It does not rerun the original transport or the independent candidate replay. All original source identity, native statement, axiom, provider, and downstream entry gates remain unchanged.

## Exact inputs

| Input | Pinned identity |
| --- | --- |
| Candidate source run | `47628758082`, attempt 1 |
| Candidate source commit | `fcd88b3c6002cd59b7a299378faf1ec61576ee72` |
| Candidate artifact | `15982458325`, 609026025 bytes |
| Candidate archive SHA256 | `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370` |
| Candidate object SHA256 | `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d` |
| Completed interface source commit | `570d4a570abc34ec38b1d79c7d9818ec9fc4f7e7` |
| Completed interface artifact | `15985109165` |
| Completed interface artifact SHA256 | `0759318da0f5dfcf343d2bb07e1efb9a3002921b1da722d2d1381259fc72ae6f` |
| Lean | 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The original candidate authentication and source gates are reused under fixed source hashes. Every fresh process must also reproduce the two exact root expression strings from the completed mismatch artifact. Their SHA256 values are fixed in `probe.py`. Matching only declaration names is insufficient.

## What is compared

The driver finds the actual `DifferentiableOn` applications inside the candidate and native root types. It identifies their topology arguments by inspecting the real declaration signatures, then compares those extracted expression trees directly. It refuses free bound variables, unexpected application counts, changed argument positions, or an expression that differs from the authenticated root. It never substitutes a separately reconstructed complex topology term.

For definitions, it records and compares archived/native `DifferentiableOn`, `DifferentiableWithinAt`, and `HasFDerivWithinAt`, then follows at most two prerequisite levels from the latter. The entire definition set is limited to seven pairs. Both types and retained bodies are compared with corresponding universe parameters aligned by position. Missing, unsafe, non-definition, or out-of-bound prerequisites are recorded explicitly. This is a bounded inspection, not a complete transitive equivalence proof.

At most 16 comparisons run, each in a fresh Lean process with a 75-second process budget. Raw inputs are written before the kernel operation. A completed `true`, completed `false`, kernel error, import/process error, and timeout have distinct output states. A resource failure does not turn into a false verdict or stop later comparisons.

After completed matches, at most three selected pairs receive a separate equality-witness attempt. The driver constructs the exact equality and a reflexivity candidate, then invokes `Environment.addDeclCore` with `doCheck := true`. Only a successful kernel-checked declaration with the permitted axiom boundary is recorded as a checked equality. No general implication adapter is guessed. A local component equality alone does not establish the full native statement.

## Result meaning

Every plan, summary, and comparison result retains `accepted: false` and `providerIssued: false`. The summary also retains `fullNativeInterfaceProved: false` and `independentReplayPerformed: false`. No provider object is exported.

`diagnosticsCompleted: true` means the requested observations were collected: all component comparisons completed and any selected equality witnesses were checked. Component matches and checked equality witnesses do not discharge the failed root-to-native statement obligation. The summary explicitly retains `priorRootInterfaceStatus: completed-mismatch` and `priorRootObligationDischarged: false`; it does not supersede the original interface result. Completed mismatches are useful diagnostic results and may produce a successful diagnostic workflow. Kernel errors, resource failures, missing evidence, or failed witness checks leave the diagnostic run incomplete while preserving the exact output obtained.

## Isolation and preservation

The workflow triggers only on `.github/workflows/axiom-component-probe.yml` and `verification/axiom-component-probe/**`. These paths do not match the running continuation workflow. Its concurrency group is also separate and does not cancel prior jobs.

Python rejection fixtures and a Lean-only smoke compile the complete probe before the candidate download or Mathlib cache fetch. The workflow retains source, authenticated provenance, raw root/component expressions, comparison and witness results, and process resource logs for 30 days. This preparation performs no local Lean execution; the first Lean validation is the cheap GitHub smoke job.

The comparison step has a 40-minute ceiling, with the stricter 75-second limit on each process. The outer job allows 85 minutes solely to accommodate bounded setup, process termination, and final evidence uploads; this does not schedule extra comparisons or extend any individual comparison.
