# Addendum to the Part I ledger

Use Supplement.tsv to update the indicated entries in Coverage.tsv. Supplement.json records each successful private check, source and log digests, the local checker receipt digest and direct import hashes. The pin is Pin.json throughout. These are separate single-file checks under the shared Lean 4.37.0 gate. Each includes any required prior local proof bodies directly, so do not combine the old and new files as imports. No old evidence is superseded for the other entries. No new transitive audit or independence claim follows.

## 4.3

Complete.lean uses the support proof from Sparse and the coordinate vectors and displacement calculation from Matching. The subtype of an occupied support is adjoined to the original index type. The helper pad then extends any family indexed by J to one indexed by Fin R via J ⊕ Fin (R − card J). The dummy terms are legal and have coefficient zero. This also works at R = 0. legal_order composes the two results and returns exactly the along predicate of Vanishing for k = R − r + 1. Only sums of exactly R scalar multiples are assumed to vanish. No coefficient mass or detection conclusion is inferred from that assumption.

## Opening of §5

Determinant.lean contains the complete previous Vanishing.lean after two additional imports. In Orb30.Cut, the exponent vector of a permutation is read off one column at a time. Injectivity rules out cancellation, giving exact mass n! and exact degree n even for an empty abstract index type. The mixed determinant expansion groups choices of columns by a finite subset s. If the original matrix factors through J, the mixed matrix factors through J ⊕ s. This proves the strict rank deficit criterion without any assumptions on the perturbing matrix. The actual middle type is a dependent sum over the list with (2^v)^2 labels for each column. The target evaluates to the identity determinant. The final separator uses the certified polynomial bound with B = 2, A = 1 + ceil(10/δ), and the fixed-width implication of test_at. Its hypotheses retain r ≤ 2^w and w ≥ 5. The upper bound δ ≤ 1 follows from the rank budget and is unnecessary as a separate premise.

## 6.1 through 6.4 and 9.11

Ranges.lean includes seven historical bodies tracked by RangeVerify.py and RangeInput.json, with imports consolidated in order and the final Grids section stopped after simultaneous_powers. The archived proofs use the original energy and flag libraries in Pin.json. The new Orb30.Strips.embed places the mask on the slice with second pair fixed at its nonzero pivot. This gives one four-site test simultaneously for all products in both families. There is no need to bound V, since it becomes a scalar on that slice. The unequal and equal versions retain the exact powers h + b + 1 and h + b + 2, respectively. The six numerical choices and the six corresponding physical-list heights have distinct namespaces, UnequalFit and Unequal. The simultaneous grids import historical schedule machinery.

## Checked evidence

CoverageUpdated.tsv combines all 33 numbered labels and the unnumbered determinant argument. The new rows precede their corresponding prior evidence. All original files, logs and pins in Results.json still match their digests.

The accepted follow-up runs are Complete.lean with complete2.log (5 reports), Determinant.lean with det3.log (21), and Ranges.lean with ranges1.log (29). Each exited 0. All 55 reports use only propext, Classical.choice and Quot.sound. Across the two batches there are 9 files, 156 reports and 143 distinct reported names. Some lines report previously checked results again. The logs include deprecation and linter warnings. Earlier numbered failed drafts have no evidentiary role.

To verify the addendum from this directory use Python -B Supplement.py Complete complete2.log Determinant det3.log Ranges ranges1.log and Python -B RangeVerify.py. These read existing logs, receipts and source bodies. They do not build Lean.
