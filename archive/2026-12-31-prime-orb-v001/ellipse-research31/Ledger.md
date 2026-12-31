# Ledger and interfaces
All agents read ERH-Local AGENTS, user handoff, Review.md, stats guide=start, discover loaded first bridge and use prior/history/equivalents before new work. Own subfolder only. Private evidence there. No shared writes except lead. Compiler admission by lead, first write drafts and inform me. No builds until admission. Work with Mathlib modules, narrow imports when possible. No sorry, admit, native_decide, new axioms. #print axioms. Separate written proofs from checks.
Namespace E31, open Finset. Sharp theorem uses h : ℤ → ℂ, Function.Periodic h (c : ℤ), ∀ n, ‖h n‖ ≤ 1. c : ℕ, hc : 0 < c. X : ℝ, hX : 1 ≤ X. s k : ℤ. Icc for integer sums. 
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
Use above local definitions copied as needed, lead deduplicates. N : ℕ with 23*(N:ℝ)^2 ≤ 16*X and 16*X < 23*((N:ℝ)+1)^2. Weighted sum ∑ s ∈ Icc (-(N:ℤ)) N, (len X s : ℂ) * mean c (row h s).

## Closing record

The [report](README.md) and [DOTS handoff](DOTS.md) supersede the initial assignments above. [The index](index/README.md) covers 76 distinct sources, 923 theorem declarations and five lemmas. [The engine record](matrix/Status31.json) totals 32 awarded points and 41 complete selected audits. The six deferred ellipse audits retain their individual workflow states. Preserve the one-sided signed long estimate as an open input.

[The continuous radial inverse and filter reconstruction](review-session/growing/Recovery.md) use the same observed function on expanding circles. [Lost31](review-session/growing/lost/Lost31.lean) treats nonconstant affine filters and includes the wrong-phase counterexample. [The blind tests](review-session/growing/reverse-test/Report.md) cover three genuine deletions and two wrong-phase cases at two endpoints. The exact theorem, the finite experiment and [the written bounded-filter extension](review-session/growing/Bounded.md) have different hypotheses.
