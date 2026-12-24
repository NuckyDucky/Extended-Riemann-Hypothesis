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

0. **Two-sided tests** (`lean/TwoSided.lean`, standard axioms only). The test f(a,b,c,d) = F(a,c)·H(b,d) separates whenever:
   - F and H are bounded;
   - tr F ≠ 0 and tr H ≠ 0;
   - Σ_{b,d} H(b,d)·M_j(F)(b,d) = 0 for every product j, where M_j(F) = Σ_{a,c} F(a,c)·T_j(a,·,c,·).

   Its pairing with the target is tr F · tr H (`target_pairing`), and its height is max|F|·max|H| (`two_sided`). Nick's `project` lift is the rank-one case H(b,d) = g(b)·[d=q] (`lift_is_two_sided`). `project` needs g to kill all N·r columns of `joint`. The two-sided test needs only **r** linear conditions on N² unknowns.

   The obstacle that remains is *avoidance*: a small H in that kernel must have nonzero trace. Generic Siegel-type arguments give heights like N^{O(r)}. Blocking needs readings whose integer structure hides the identity (for example, the blind product blocks every F supported on the diagonal). So the question becomes whether four-cycle products can build such blocking lattices for every F.

1. **Polynomial-height projections on dense lists** (directly usable with `project`). Search the adversarial lists in `experiments/2026-12-14` for F with entries up to N^B (B = 1, 2), tr F ≠ 0, and 2·dim(joint t F) ≤ N. *Success* gives an explicit witness through an existing theorem. *Failure* at small B is evidence only.
2. **θ-weighted flattenings** (quantum functionals F_θ) as further projection families beyond the unit-bounded contrasts.
3. **A mod-2^k analogue of a spectral point** with a strict four-point gap, which would be the arithmetic form of question E. **Not new:** Nick's `verification/liu-cylinder/Supplements.md`, Appendix C.1 (Liu pp. 237–243), already describes *modular points* that are monotone for Liu's blocked order on integral representatives (X^n = P + G + E with G ∈ 2^{cn}𝒪_K), together with Liu's trace criterion and Lemmas C.1–C.3. This lead should start from that machinery, not from scratch. Our exact F₂ ranks (2 and 4 at w = 1, 2) are its smallest shadow.

## 4. Data points the comparison tabulated

The nonnegative optimum from `support-leakage` is N for even w and 2N for odd w: 4, 4, 16, 16 at w = 1–4. The exact F₂ rank, which allows cancellation, is 2 at w = 1 and 4 at w = 2. At w = 2 the two coincide, so cancellation over F₂ buys nothing there. At w = 1 it halves the count. Whether F₂ cancellation helps at w ≥ 3 is open. A w = 3 search, with 8⁴ = 4096 entries, would need more symmetry reduction than the z3 runs used here.

## 5. Two checks made on 24 December

**(a) Parity tests reduce to exact separation under `Fit`'s normalization.** `RootedPrice.Fit` uses one common denominator 2^E with E = (A+9)w, integer coefficients |cᵢ| ≤ 2^{(2A+9)w}, Binary terms, modulus 2^{Aw} and error 2^{−Aw}. Clearing the denominator gives

  |2^E·Y − Σ cᵢTᵢ − 2^{E+Aw}z| ≤ 2^{9w},

so the integer error is up to 2^{9w}, not below 1. Take a mod-2^K test: ⟨f,Tᵢ⟩ ≡ 0 (mod 2^K) and ⟨f,Y⟩ odd.
- If K ≤ E, the test says nothing about Y.
- If K ≥ E+1, it blocks the fit once ‖f‖₁·2^{9w} < 2^E, i.e. ‖f‖₁ < 2^{Aw}. But then |⟨f,Tᵢ⟩| ≤ 2^{Aw+2w} < 2^{E+1}, so the congruence forces ⟨f,Tᵢ⟩ = 0 exactly.

So under this normalization, parity tests give nothing beyond Nick's `Separation` (exact integer separators). In particular a lower bound on the exact F₂ four-cycle rank (2 and 4 at w = 1, 2) does **not** by itself give the obstruction. This is a statement about this normalization and this kind of test only. Any parity argument that works must use more structure than "f annihilates each Tᵢ modulo 2^K".

**(b) The classical spectral points have no gap here.** A sum Σ Tⱼ is a restriction of the direct sum ⊕ Tⱼ, so every spectral point gives φ(Y) ≤ r·maxⱼ φ(Tⱼ).
- **Quantum and support functionals:** F^θ(T) ≤ 2^{Σθₖ log dim Vₖ} = N for every tensor on four sites of dimension N, and F^θ(Y) = N because all four marginals of the crossing are maximally mixed. So they give r ≥ 1.
- **Flattening ranks across a single cut:** the terms can reach N² across either cut. So they also give r ≥ 1, and the pair of cuts gives r ≥ 2.

Hence a positive four-point gap needs a spectral point that tells the diagonal pairing from the edge pairings beyond local dimension. The only one known on this configuration is mean width, which is **[OpenAI]**'s Euclidean price theorem (Bryant–Tupper §6). This is scoped to the known families; Bryant–Tupper §7 leaves the general characterization open.

**What this means for the spire.** The Dottie/quaternion geometry readily supplies Euclidean four-point configurations with gap √2−1 (the corners ±i, ±j). What is missing is not the geometry but **spectrality**: monotonicity of the induced diversity under the cylinder's arithmetic order. One direction of that is **[OpenAI]**'s `plane`, the other is the open converse in PRICE-CHAIN-MAP.md.
