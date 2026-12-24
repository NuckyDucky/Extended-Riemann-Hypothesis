# Where diversity theory meets bounded integer witnesses

*24 December 2026. This responds to the comparison of Bryant–Tupper with the repository, whose target is a witness f with ⟨f,Tⱼ⟩ = 0 for all j, ⟨f,Y⟩ ≠ 0 and ‖f‖₁ ≤ N^C. OpenAI material is marked **[OpenAI]**.*

## 1. Two levels that the comparison should keep apart

| Level | Objects | What a strict four-point gap gives |
|---|---|---|
| Exact (a field) | Strassen spectral points, Bryant–Tupper spectral diversities | A lower bound r ≥ 2^{w·g} on the exact four-cycle rank (DIVERSITY-NOTES.md). Through the paper's theorems alone, no bounded integer witness. |
| Arithmetic (short tests) | **[OpenAI]** `TensorPrice.Price`: `IsPrice.tx` requires monotonicity under `AsymptoticOrder`, which is defined through `AsymptoticSpan` and `DualBound` (short integral dual tests) | A price with strict gap gives failure of the span. Whether that failure has the full uniformity the obstruction needs (fixed C, D; infinitely many w; **every** admissible list) is **not** given by the definitions. A price gap gives ¬AsymptoticSpan in the form "for every alphabet, infinitely often", while the obstruction needs "infinitely often, for every list", and no converse to `cannot_buy` is proved (PRICE-CHAIN-MAP.md, quantifier check). |

What is already formalized in Nick's repository is `CylinderSeparation.equivalence : Separation ↔ RootedPrice.Obstruction` (with C = 2A + 3 one way and A = C + 5 the other) and `CylinderCore.core_iff : Core ↔ Obstruction`. **[OpenAI]** `NoCrossing` is **one sufficient route** to the obstruction (`RootedPrice.obstruction`). It is not shown to be the only one.

## 2. The linear-algebra picture (corrected 24 December after review)

*An earlier version of this section was wrong. It claimed that polynomial-height witnesses require projection rank ≤ N/2, that dense lists need witnesses of height N^{Θ(N)}, and that no diversity-theoretic argument could supply witnesses. Those claims confused an upper bound with a lower bound and misdescribed `Dense`. They are withdrawn.*

What is actually true:
- **Siegel-type bounds are only upper bounds.** With n unknowns, M equations and polynomial entries, Siegel's lemma gives polynomial height whenever M ≤ (1−η)n for a fixed η > 0, not only at n/2. Near full rank the guarantee weakens, but the shortest witness can still be tiny. For example, rank n−1 can still have the unit vector e_n as a separating witness.
- **A kernel vector need not separate.** Siegel's lemma gives f with Af = 0, not ⟨f,Y⟩ ≠ 0. Nick's `CylinderProjection.ideal` (the projected target is tr(F)·I) and `liftTest` (f̃(a,b,c,d) = [d=q]·f_b·F_ac) are exactly what turn a short projected kernel vector into a short separating witness.
- **The original system is sparse.** It has at most r ≤ 2^{w/D} equations in N⁴ unknowns. The difficulty is separation, not density of that system.
- **`CylinderCore.Dense` is narrower than I said.** It requires `Full`, a sum-of-weights condition over **unit-bounded** signed contrasts, and joint rank > N/2 for **unit-bounded** F (|F| ≤ 1). Nick's `dense` proves ¬Separates 24 ⇒ Dense, not the converse. So a dense list may still have short witnesses. `Dense` marks what the current sufficient tests do not eliminate, not certified hardness.
- **There is room left inside the existing framework.** `CylinderProjection.project` accepts |F| ≤ 2^{Bw} and yields `Separates (7B+24)`. `Dense.columns` only rules out B = 0. A dense list could therefore still have a polynomial-height F with tr F ≠ 0 and joint rank ≤ N/2, which already gives a witness by an existing theorem.

Whether the residual class needs parity, other arithmetic structure, stronger linear algebra or a diversity-theoretic construction is **undetermined**.

## 3. Concrete leads

1. **Polynomial-height projections on dense lists** (directly usable with `project`). Search the adversarial lists in `experiments/2026-12-14` for F with entries up to N^B (B = 1, 2), tr F ≠ 0, and 2·dim(joint t F) ≤ N. *Success* gives an explicit witness through an existing theorem. *Failure* at small B is evidence only.
2. **θ-weighted flattenings** (quantum functionals F_θ) as further projection families beyond the unit-bounded contrasts.
3. **A mod-2^k analogue of a spectral point** with a strict four-point gap, which would be the arithmetic form of question E. Our exact F₂ ranks (2 and 4 at w = 1, 2) are its smallest shadow.

## 4. Data points the comparison tabulated

The nonnegative optimum from `support-leakage` is N for even w and 2N for odd w: 4, 4, 16, 16 at w = 1–4. The exact F₂ rank, which allows cancellation, is 2 at w = 1 and 4 at w = 2. At w = 2 the two coincide, so cancellation over F₂ buys nothing there. At w = 1 it halves the count. Whether F₂ cancellation helps at w ≥ 3 is open. A w = 3 search, with 8⁴ = 4096 entries, would need more symmetry reduction than the z3 runs used here.
