# Actual Axiom derivative frontier inspected

[Run 47690519228](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47690519228), source `9e208fdc451169e650f9a4b6dc7cfdb6b4c2757c`, passed smoke job `146211688304` and diagnostic job `146211856623`.

The imported `AxiomMainArchived.HasFDerivAtFilter` and native `HasFDerivAtFilter` are both **inductive** declarations. Their exact declaration types compare equal; the actual constants compare unequal. These are two completed comparisons (one match, one mismatch), without timeout or comparison error. No body comparison is fabricated for an inductive declaration. Actual constructors, fields, recursor rules and available isLittleO/isLittleOTVS APIs are preserved in full in `discovery/plan.json`.

The constructor fields mention different continuous-enorm instance paths. This source-level difference is observed; it does not by itself establish the sole mismatch cause. Both actual normed-space `hasFDerivAtFilter_iff_isLittleO` theorems are present and their raw types expose a common Asymptotics.IsLittleO conclusion with the same explicit hypotheses. This supports proposing a separately checked, explicitly scoped compatibility proof; none is established by this diagnostic.

The previous eight component comparisons and witnesses 0,1,6 remain valid within their recorded scopes. Neither original native root mismatch is discharged, and no provider is issued. The original input ZIP was reauthenticated and retained in artifact `16004069960`; it is a quarantined candidate, not an accepted provider. Exact source/artifact/file hashes are in `provenance.json`. Every Lean operation ran on GitHub.
