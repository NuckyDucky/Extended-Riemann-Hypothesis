# Exact AxiomMath complex differentiability compatibility

This six-theorem adapter is a bounded response to the actual frontier result in
[run 47690519228](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47690519228),
job `146211856623`, source `9e208fdc451169e650f9a4b6dc7cfdb6b4c2757c`.
The original transported candidate and every original provider gate remain
unchanged. New hosted verification is required before this adapter is accepted
within its scope.

## Mathematical justification and exact scope

The new frontier inspection records that both archived and native
`HasFDerivAtFilter` are inductives. Their declaration types match, while their
actual constants do not. That result is separate from the earlier derivative
definition-value mismatches and does not establish a sole mismatch cause.

Both actual imported environments also contain
`hasFDerivAtFilter_iff_isLittleO`. Their full recorded types have the same
normed-space hypotheses and the same `Asymptotics.IsLittleO` right side. After
replacing only the archived frontier name for comparison, the raw types differ
only in one generated lambda binder name. The bridge uses these two already
proved equivalences directly; it does not equate the two inductive constants by
definitional reduction.

The source specializes to **complex functions, complex continuous linear maps,
and arbitrary filters on `ℂ × ℂ`**. The required normed-space instances are the
ordinary complex instances already present in the exact root interface. There
is no added mathematical premise. It proves filter-derivative equivalence by
iff transitivity, then lifts through `HasFDerivWithinAt`, the existential
derivative in `DifferentiableWithinAt`, and the universal condition in
`DifferentiableOn`.

Two separate wrappers apply that equivalence to the differentiability conjunct
of their own original main or quantitative root. Both are explicitly annotated
with the unchanged `AxiomDedekindStableChallenge.statement`:

> For every number field `K`, there is `f : ℂ → ℂ`, differentiable away from
> `{1}`, agreeing with `NumberField.dedekindZeta K` on `Re(s) > 1`, and nonzero
> when `Re(s) > 31/32` and `s ≠ 1`.

The coefficient identity, all number-field quantifiers, excluded point and
nonvanishing threshold are carried through unchanged. No critical-line RH or
unconditional ERH conclusion is claimed. The source does not replace, rename,
or edit either original archived theorem.

## Evidence and checks

The actual frontier artifact is `16005431281`, SHA-256
`296b9d87e6eebd683cf623ae8b1d71a21cb1ba4882d834056f3efaf4db2801b0`.
`bridge.py` pins the exact raw type and available proof-expression hashes of
both frontier declarations and both iff theorems. The successful original
candidate replay remains separately recorded in run `47644316753`, job
`146065724119`; this task does not rerun unchanged original transport or either
known original definitional mismatch.

The isolated hosted workflow requires:

1. The protected-source gate and rejection fixtures; Lean elaboration of the
   complete small audit driver before any candidate download; exact hashes of
   the proof and audit sources are passed to the heavy job. This first smoke
   does **not** claim to elaborate the candidate-dependent proof source.
2. The unchanged authentication of candidate artifact `15982458325`, its
   609,026,025-byte ZIP, sealed manifest, all original source/configuration pins,
   and candidate object SHA-256
   `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d`.
   The exact ZIP is retained before further proof work.
3. Fresh compilation of all six adapter theorems on Lean 4.35.0 at
   `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib
   `56a005855ea17e0b0958f73ec801ae140b0a1679`, at the established `-M14000` cap.
4. A separate exact-object audit of both native wrapper types, full type/proof
   reports for all six theorems, and transitive axiom scans. Each wrapper must
   directly reference its own original root; the filter bridge must reference
   both actually inspected iff theorems. Original root type hashes and the
   exact 5,212-module closure (the prior closure plus this one adapter) are
   required. Actual original proof expressions are retained and hashed.
5. Fresh independent replay of the exact saved adapter module using the
   unchanged `ReplayOne.lean`, with a unique module/path-bound replay marker.
   Object hashes before and after replay must agree. This task does not claim
   another independent replay of the unchanged imported candidate.

The compilation, audit and adapter replay budgets are respectively 10, 5 and
45 minutes; each subprocess retains resource and failure evidence. The workflow
does not select the old transport, continuation, component, or frontier jobs.
All Lean execution is on GitHub.

## Receipt interpretation

Only after the fresh gates pass may the receipt set
`exactNativeWrapperTypeMatched`, `checkedCompatibilityProofPassed`,
`adapterIndependentReplayPassed`, and `compatibilityVerified` true. The original
relocated roots remain definitionally mismatched; their proofs are used through
checked wrappers. `accepted` and `providerIssued` stay false because this
workflow does not run the original native-provider issuance protocol.

The remaining provider work is explicit: emit and independently replay the
actual native provider object, compile/replay the unchanged quantitative entry
and upstream Main, and satisfy the original `axiom_main_gate.py` issuance gate.
No partial object or component equality substitutes for those gates.
