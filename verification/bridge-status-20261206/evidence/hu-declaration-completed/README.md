# Completed Hu derivative diagnostics

[Run 47691136584](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47691136584), source `fe938d658a87f51d399ac89f9ffbc1fb47930818`, passed hosted smoke job `146213635133` and diagnostic job `146213769379`. The cache repair restores the exact Mathlib umbrella imported by the authenticated original candidate. All original diagnostic Lean source and proof/provider gates remain unchanged.

Nine comparisons completed without error or timeout: six matches and three mismatches. The two topology terms extracted from actual root positions5 and9 match. The declaration types of DifferentiableOn, DifferentiableWithinAt, HasFDerivWithinAt and HasFDerivAtFilter match. The first three definition bodies mismatch. Both HasFDerivAtFilter declarations are actual inductives with13 parameters and0 indices; their constructor fields and recursor rules are retained in `discovery/plan.json`. A definition-body comparison is not meaningful for those inductive declarations and is not fabricated. The HasFDerivAtFilter constants themselves were not compared in this Hu run.

Separate kernel-checked equality witnesses cover indices0,1,8. Index8 proves equality of the declaration types, not equality of the inductive propositions. These diagnostics do not establish a sole mismatch cause or a native provider.

The complete original candidate remains quarantined and authenticates back to original root/helper/auxiliary/anchor checks and full kernel replay. Its earlier independent candidate replay is unchanged. Original native-statement mismatch remains open; an explicitly scoped compatibility proof must be checked before native provider gates can pass. No original full transport was repeated, and no local Lean execution occurred.

Exact raw discovery, comparison/witness results, resource logs and source/artifact hashes are retained here. Repeated per-process root/declaration JSON copies and duplicated comparison inputs remain in the authenticated source ZIP and are indexed separately in provenance; the complete discovery plan, root types and summary are retained byte for byte.
