# Where diversity theory meets bounded integer witnesses

*24 December 2026. This responds to the comparison of Bryant–Tupper with the repository, whose target is a witness f with ⟨f,Tⱼ⟩ = 0 for all j, ⟨f,Y⟩ ≠ 0 and ‖f‖₁ ≤ N^C. OpenAI material is marked **[OpenAI]**.*

## 1. Two levels that the comparison should keep apart

| Level | Objects | What a strict four-point gap gives |
|---|---|---|
| Exact (a field) | Strassen spectral points, Bryant–Tupper spectral diversities | A lower bound r ≥ 2^{w·g} on the exact four-cycle rank (DIVERSITY-NOTES.md). **No bounded integer witness.** |
| Arithmetic (short tests) | **[OpenAI]** `TensorPrice.Price`: `IsPrice.tx` requires monotonicity under `AsymptoticOrder`, which is defined through `AsymptoticSpan` and `DualBound`, i.e. short integral dual tests | A price with strict gap, which is Liu's E, gives ¬AsymptoticOrder, hence ¬AsymptoticSpan, hence **short witnesses at infinitely many widths**. Unfolding `DualBound` gives entries integral with height ≤ 2^{cn}, and at most 2^{εn} competitor words. |

So an arithmetic price does supply the witnesses, non-constructively, through its definition. An exact spectral point does not. The step from the exact level to the arithmetic level is what **[OpenAI]** `NoCrossing` (the Diagonal assembly) provides. In Nick's cylinder language, it is `RootedPrice.Obstruction`.

## 2. Why rank arguments stop at the `Dense` lists (Siegel's lemma)

Turning exact non-membership into a bounded integer witness is Siegel's lemma. A homogeneous integer system with M equations, n unknowns and entries ≤ B has a nonzero integer solution of height ≤ (nB)^{M/(n−M)}.

- **M ≤ n/2:** the height is ≤ nB, which is polynomial. This is the mechanism in `CylinderCut.kernel` (the pigeonhole), `CylinderContrast`, `CylinderProducts` and `CylinderProjection`. Each finds a projection where the competitors impose at most N/2 equations on N unknowns.
- **`CylinderCore.Dense`** is defined as the lists where every such projection (signed contrasts, joint tests, every width) has rank above N/2. There Siegel's bound degenerates to N^{Θ(N)}, and the Hadamard / Cramer construction from a full-rank minor gives k^{k/2} with k ~ N. **Neither is polynomial.**

**Consequence.** For dense lists, a polynomial-height witness must use arithmetic structure that rank cannot see. **[OpenAI]**'s route uses parity: two compressions each cost at most 1/4 modulo even integers, and an odd integer cannot be within 1/2 of zero (cylinder-crossing README). No exact spectral diversity, cut, quantum functional or mean width can supply this by itself, because each one only certifies exact (field-level) separation.

## 3. Where diversity theory could still help (open, testable)

1. **Choosing projections.** For a fixed witness height, the classical spectral points form a natural, closed family of local projections. One could ask whether a dense list must still be low-rank under some θ-weighted flattening (the quantum functionals F_θ, Botero et al.) that is not among the contrasts in `CylinderCore`. *Test:* evaluate F_θ on the `experiments/2026-12-14` adversarial lists. *Falsified if* every F_θ stays above the N/2 threshold on them.
2. **A parity analogue of a diversity.** The compression argument works modulo 2. A set function on the four sites that is monotone under restriction modulo 2^k would be a mod-2^k spectral point. Whether one exists with a strict four-point gap is the arithmetic form of question E. Our exact F₂ ranks (2 and 4 at w = 1 and 2) are the k = 1, exact-match shadow of it.

## 4. Data points the comparison tabulated

The nonnegative optimum from `support-leakage` is N for even w and 2N for odd w: 4, 4, 16, 16 at w = 1–4. The exact F₂ rank, which allows cancellation, is 2 at w = 1 and 4 at w = 2. At w = 2 the two coincide, so cancellation over F₂ buys nothing there. At w = 1 it halves the count. Whether F₂ cancellation helps at w ≥ 3 is open. A w = 3 search, with 8⁴ = 4096 entries, would need more symmetry reduction than the z3 runs used here.
