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

   Its pairing with the target is tr F · tr H (`target_pairing`), and its height is max|F|·max|H| (`two_sided`). Nick's `project` lift is the rank-one case H(b,d) = g(b)·[d=q] (`lift_is_two_sided`). The rank-one test needs r linear conditions on the N unknowns g with g(q) ≠ 0 (`project`'s *hypothesis* bounds the rank of all N·r columns of `joint` only because q is not known in advance; its proof uses the r columns at q). The two-sided test needs r linear conditions on **N²** unknowns with tr H ≠ 0. The gain is N² unknowns instead of N; `two_sided` takes the existence of H as a hypothesis. (Corrected after reviewer item 13.)

   The obstacle that remains is *avoidance*: a small H in that kernel must have nonzero trace. Generic Siegel-type arguments give heights like N^{O(r)}. A list can block two-sided tests in two ways: (1) rationally, when the identity lies in span_ℚ{M_j(F)} (for example, the blind product blocks every F supported on the diagonal); or (2) by height, when the identity is outside the span but every trace-nonzero kernel vector is taller than 2^{Cw}. The question is whether four-cycle products can do either for every F. (Reviewer item 21.)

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

What this proves: **parity tests that block by the ℓ¹ error estimate are already exact separators.** A parity test of large norm is not shown to be useless, only not shown to block, because the adversary's error vector is constrained rather than arbitrary. So a lower bound on the exact F₂ four-cycle rank (2 and 4 at w = 1, 2) does not by itself give the obstruction through this estimate. (Narrowed after reviewer item 15.)

**(b) Classical spectral points and the gap (corrected after reviewer item 18).** A sum Σ Tⱼ is a restriction of the direct sum ⊕ Tⱼ, so every spectral point gives φ(Y) ≤ Σⱼ φ(Tⱼ).
- **Quantum and support functionals:** F^θ ≤ N on every tensor with four sites of dimension N, and F^θ(Y) = N. So they give r ≥ 1.
- **The two edge cuts.** A term with bonds 2^u (edges 12, 34) and 2^v (edges 23, 41) has rank ≤ 4^v across {12}|{34} and ≤ 4^u across {14}|{23}, so **rank₁·rank₂ ≤ 4^{u+v} ≤ N²**. Y has rank N² across both. Each single cut does tell the diagonal pairing from the edge pairings (Y has rank 1 across {13}|{24}). Each fails alone because one-sided terms can reach N² across it. The joint constraint gives r ≥ 2.
- **The open classical candidate** is the mixture δ_θ = θ·δ_{12|34} + (1−θ)·δ_{14|23}. It is a diversity, with d₁₃ = d₂₄ = 1, d₁₂ = d₃₄ = 1−θ, d₂₃ = d₄₁ = θ and δ(X) = 1, so its normalized gap is **1 − |2θ−1|, equal to 1 at θ = ½**. If δ_{1/2} were spectral, DIVERSITY-NOTES would give r ≥ 2^w, matching the exact F₂ ranks 2 and 4 at w = 1, 2. **Update (24 December, LITERATURE-1224.md): not spectral, by comparison with OpenAI's theorem.** Realizable spectral pseudometrics satisfy Ptolemy's inequality (OpenAI's CAT(0) embedding, as cited by Wang–Cao–Li–Gao, Prop. 3). δ_θ needs 1 ≤ θ² + (1−θ)², which fails for every 0 < θ < 1. Alpöge's quadrilateral inequality gives the same verdict. So the edge-cut mixtures are not spectral; this is a comparison result, not ours. (Earlier text: the obvious realizer √(rank₁·rank₂) is ⊕-superadditive, so it is not itself a spectral point; spectrality only needs some spectral point that agrees on padded GHZ tensors.)
- **The w = 3 SAT run** is now data on exact F₂ rank, not a spectrality test. **Outcome (24 December): undecided; see §10.** (Original proposal: a decomposition of X₃ into 7 four-cycle terms, over F₂, F₃ or as a real border decomposition, would show δ_{1/2} is not spectral and cap the rate at log₂7/3 ≈ 0.936. Real least squares is **not** reliable at w = 3: it fails the known 8-term positive control (`review-1224/cycle_rank_w3_control.json`). Use SAT with the gauge normal form.)

Mean width (**[OpenAI]**, Bryant–Tupper §6) gives gap √2−1 on this configuration. Whether any other spectral point gives a positive gap is open.

**What this means for the spire.** The Dottie/quaternion geometry readily supplies Euclidean four-point configurations with gap √2−1 (the corners ±i, ±j). What is missing is not the geometry but **spectrality**: monotonicity of the induced diversity under the cylinder's arithmetic order. One direction of that is **[OpenAI]**'s `plane`, the other is the open converse in PRICE-CHAIN-MAP.md.

## 6. Dense lists, computed (24 December)

Data and scripts: `numerics/dense_projection/` (`summary.json`, `results_w1.json`–`results_w5.json`). **Computation, not proof.**

**Lists.** 176 candidates at w = 1–5 (N = 2–32): the Dec 14 replay's generators (all five Dec 14 digests regenerate exactly) and random binary products of mixed shape. Lists passing the unit-bounded `Dense` tests:

| w | Dense / candidates | Dense check |
|---|---|---|
| 1 | 3 / 37 | exhaustive |
| 2 | 18 / 34 | exhaustive |
| 3 | 18 / 35 | contrasts exhaustive; columns sampled |
| 4 | 25 / 35 | sampled |
| 5 | 25 / 35 | sampled |

**`project` with |F| ≤ N^B** (B = 1, 2; 46 Dense lists). No separating F was found. The best joint ranks stayed above N/2:

| w | best rank | N/2 |
|---|---|---|
| 1 | 2 | 1 |
| 2 | 3–4 | 2 |
| 3 | 5–8 | 4 |
| 4 | 10–16 | 8 |
| 5 | 18–32 | 16 |

Exhaustive only at w = 1; heuristic elsewhere.

**Two-sided tests** (`lean/TwoSided.lean`). Every searched Dense list has a two-sided witness with **max|f| = 1**, using F = E₀₀ or E₀₀ − E₀₁ with a small H. The search agent checked all 370 witnesses it found. I re-checked a sample of 20 at w = 2–5, 8 of them on lists marked Dense at w = 4–5, with a separate contraction and pairing (`indep_verify.py`). All passed. At even w, F supported on the diagonal is blocked by the Dec 14 "transpose" product, which reads only [b=d]; F with off-diagonal mass works.

**Original Dec 14 lists.** Cases 1–4 are not Dense: the hash products vanish on odd labels, and one word is a height-1 witness. Case 5 (w = 8, 22 products) is separated by `project` with the unit F = E₀₀ − E₀₁ (joint rank 37 ≤ 128).

**What this does and does not show.**
- **Shown:** at these widths, two-sided tests separate lists that the unit-bounded `project` tests, and heuristic searches with higher-height F, do not.
- **Not shown:** anything uniform in w. Small widths are easy in general: the fully general test also found height-1 witnesses (two words with equal readings and different Y) at w = 1–2 and often at w ≥ 3. That `project` fails at any height is shown only at w = 1. Dense labels at w ≥ 3 are sampled.
- **Next:** test it from the other side. Can an adversary build lists of r ≤ 2^{w/D} products that block every two-sided test of small height? If one can, what does it need?

## 7. Are all tests spanned by two-sided tests? (24 December)

Let V = span_ℚ{T_j} in ℚ^{N⁴} and L = V^⊥, the space of all tests that kill every product. Two-sided tests are exactly the elements of L that have rank one across the (a,c)|(b,d) split. If L is spanned by those elements, then whenever any test separates exactly (Y ∉ V), some two-sided test does too. In that case two-sided tests lose nothing at the exact level, and only height remains.

**Computed** (`numerics/rank_one_span/`, exact mod p = 2³¹−1; agreement with ℚ is generic, not proved). Method: sample F from five families (random unit, E_aa − E_ac, single entries, permutation differences, sparse), take a kernel basis of H ↦ (⟨H, M_j(F)⟩)_j, collect the F⊗H vectors, and compare the rank of the collection with dim L.

| w | lists | dim L | spanned by two-sided tests |
|---|---|---|---|
| 1 | 12 | 11–14 | 11 of 12. One list (r = 5) keeps a gap of 1 even with every F ∈ {−2,…,2}^{2×2}. Two-sided tests still separate it |
| 2 | 12 | 247–251 | 12 of 12 |
| 3 | 4 Dense | 4086–4090 | 4 of 4 |

With the first, smaller sample (stop at 3·dim L vectors, two F families) several w = 2 lists showed gaps of 1–11. Richer sampling closed all of them. So gaps found by sampling are not evidence on their own.

**Hypothesis H2 (open).** For lists of r ≤ N^{1/D} products, V^⊥ is spanned by its rank-one elements across (a,c)|(b,d). This is a question about codimension-r linear sections of the Segre variety of N²×N² rank-one matrices, with r far below N². Spanning can fail when r ≥ N²: field-like subspaces contain no rank-one matrices at all. H2 plus Y ∉ V (r below the exact rank of Y) would make exact two-sided separation automatic, so the obstruction's difficulty would be purely about height.

## 8. H2 is algebraic reflexivity: a structural consequence (24 December)

**Duality.** The direction used below is proved in Lean: `lean/TwoSidedReflexive.lean`, `separates_of_reflexive`. If 𝒜 is reflexive and Y ∉ V, some rank-one test kills V and separates Y; any field, standard axioms only. The converse direction is derived on paper only. View each element Z of V = span{T_j} as an N²×N² matrix across the (a,c)|(b,d) split, Z[(a,c),(b,d)]. Let U = ℚ^{(a,c)} and W = ℚ^{(b,d)}, let 𝒜 = {Zᵀ : Z ∈ V} ⊂ Hom(U, W), and let S be the span of the rank-one elements u⊗w of L = V^⊥.
- u⊗w ∈ L ⟺ w ⊥ 𝒜u = {Zᵀu : Z ∈ V}.
- Hence S^⊥ = {Q : Qᵀu ∈ 𝒜u for every u}.
- S = L ⟺ S^⊥ = V ⟺ **𝒜 is algebraically reflexive**: every map T with Tu ∈ 𝒜u for all u lies in 𝒜. This is the standard definition, as quoted in de Seguins Pazzis, arXiv:1312.7800, §1.1.

So H2 says exactly that the operator space spanned by the products, across the diagonal cut, is algebraically reflexive.

**Published theorem used.** Meshulam–Šemrl, *Locally linearly dependent operators and reflexivity of operator spaces*, Linear Algebra Appl. 383 (2004) 143–150: over a field with more than n elements, a non-reflexive n-dimensional operator space contains a nonzero operator of rank ≤ 2n−2. The cardinality condition was later shown unnecessary (*On the minimal rank in non-reflexive operator spaces over finite fields*, Linear Algebra Appl. 462 (2014)). Statement quoted from arXiv:1312.7800 §1.1; the originals were not read here.

**Consequence (conditional on that theorem).** Suppose some test separates exactly (Y ∉ V) but no two-sided test does. Then Y ∈ S^⊥ ≠ V, so 𝒜 is not reflexive, so **some nonzero combination Σλ_jT_j has rank ≤ 2·dim V − 2 ≤ 2r − 2 across the (a,c)|(b,d) cut.**

**Why it matters.**
- A single product's matrix across this cut factors through its four bonds (rows (a,c) ↦ A_a(i,y)C_c(k,x), columns (b,d) ↦ B_b(i,x)D_d(k,y)), so its rank can be as large as N². The target Y = vec(I)vec(I)ᵀ has rank 1 there.
- The bound only bites when 2r − 2 < N². That is our regime, r ≤ N^{1/D}; at w = 1 it is vacuous, which fits the one w = 1 gap in §7.
- So exact blocking of two-sided tests forces the adversary to build combinations that look target-like (low rank) from the diagonal cut. The Dec 14 "transpose" and blind products are rank-1 examples.
- This says nothing about heights.

**Next steps.** Check, for each list the adversary experiment produces that blocks two-sided tests, the minimal rank across (a,c)|(b,d) of combinations of its products.

## 9. Separator against adversary (24 December)

Data: `numerics/adversary_twosided/` (`summary.json`, `game_w*.json`, `controls_w*.json`). **Computation, not proof.**

**An exact 2^w-term decomposition, entries ±1.** At one bit, [a=c][b=d] = [a=b][c=d] − ε(a,d)ε(b,c), the 2D Levi-Civita identity ε_ad ε_bc = δ_ab δ_cd − δ_ac δ_bd. The w-th tensor power expands into 2^w four-cycle terms of every split (u, w−u), with entries in {−1,0,1}. So the exact four-cycle rank of X_w is ≤ 2^w over every ring; over F₂ the minus sign disappears. Checked to sum to Y at w = 1–4 (`selftest.json`).

**The game.** The separator searches two-sided witnesses on both sides. The adversary adds products that break the witnesses found so far.

| w | adversary | r when the separator first failed | blocking list after pruning |
|---|---|---|---|
| 2 | decomposition pieces, blind start | 6 | 4 = one full decomposition |
| 2 | decomposition pieces, empty start | 7 | 4 = one full decomposition |
| 2 | greedy | 11 | 4 = one full decomposition |
| 3 | decomposition pieces, empty start | 8 | 8 = one full decomposition |
| 3 | greedy | no failure up to r = 16 | — |
| 4 | runs stopped at r = 6 | no failure | — |

- **Blocking.** Every failure was rational and trivial: Y in the span of a full decomposition. No height-only blocking appeared.
- **Heights.** Every witness found had height 1.
- **Controls.**
  - A full decomposition blocks everything; at w = 2 this was checked over all 21.5M unit F with tr F > 0, both sides, plus an exact re-check.
  - A decomposition minus any one term is separated at height 1, for every term at w = 2 and 3.
  - All Dense lists (18 at w = 2, 19 at w = 3) have verified height-1 witnesses.

**Reading.** At these sizes, two-sided tests separate whenever Y is outside the span, with height 1. This is what H2 (§7) predicts. Not shown: that no list of fewer than 2^w products blocks, or anything for w ≥ 4 beyond r = 6. The greedy adversary is weak, and the small-r annealing adversary is uncalibrated.

## 10. Is X₃ a sum of 7 four-cycle terms? (24 December)

Data: `numerics/sat_w3/` (`STATUS.md`, `results/summary_r7_f2.json`, and the encoder, runners and lemma scripts). **Not decided.**

**Context.** X_w has an exact 2^w-term decomposition with ±1 entries (§9, the tensor-powered Levi-Civita identity), so r(X₃) ≤ 8 over every field. The run asked whether 7 terms suffice over F₂.

**Result.** The 7-term candidates split into 35 classes by term type: how many terms of each split (3,0), (2,1), (1,2), (0,3), up to the mirror symmetry. Each class passes the two edge-cut rank tests.
- **13 are closed** by sound arguments. Two of them are also closed by solver UNSAT on the exact encoding: (1,0,0,6) and (2,0,0,5).
- **22 are open.**
- **No 7-term decomposition was found.**
- **Solver timeouts carry no evidence.** As a positive control, the solvers failed to rediscover the known 8-term decomposition from scratch within 1500 s. At w = 2 the same encoding settles everything in seconds (r = 4 SAT, r = 3 UNSAT).

**The two exclusion arguments.** Both use the {14}|{23} flattening, on which X acts as V ↦ Vᵀ.
- **(i) Substitution lemma (any field).** For a subspace Q of dimension m, m·(8 − dim Z_Q) ≤ dim W_Q. Here Z_Q spans the output rows of the (3,0) and (2,1) terms on inputs with rows in Q, and W_Q is the image of the (1,2) and (0,3) terms. The coordinator checked the proof by hand: the images fill the 8m-dimensional space Q⊗F⁸, which meets F⁸⊗Z_Q in Q⊗Z_Q. The per-term bounds and the restrictions (A) and (B) follow from the bond dimensions.
- **(ii) H-kernel bound (F₂ and F₃).** For any (3,0) term H = M(a,b)M′(c,d), rank(X − H) ≥ 28 on this flattening. The proof has two parts:
  - **Reduction.** Gauge M to I_r ⊕ 0, then reduce to K_r(N) = {W : Wᵀ = WN} with N = M′₁₁. The coordinator checked this by hand.
  - **Enumeration.** max_N dim K_r(N) = r(r+1)/2 ≤ 36 for r ≤ 8. The coordinator re-derived this independently (`coordinator_check_hkernel.py`), building every similarity class from elementary divisors:
    - F₂: 2, 6, 14, 34, 74, 166, 350, 746 classes;
    - F₃: 3, 12, …, 11,514 classes.
    - In both fields the maximum is r(r+1)/2, attained only by the identity class.

**What would close more.** A two-H-term version of (ii) would close seven more classes: (2,0,2,3), (2,0,3,2), (2,1,0,4), (2,1,1,3), (2,1,2,2), (0,5,0,2) and (1,4,0,2). Random and hill-climb searches found at most dimension 25 for two H terms, but this is **unproved** and nothing relies on it.

**Reading.** Whether r(X₃) ≤ 7 over F₂ remains open. A decomposition with fewer terms pads with zero terms to 7, so this one question covers every r ≤ 7. Only r(X₃) ≤ 8 is known; this run gives no lower bound beyond excluding the 13 closed classes. The sub-2^w question at w = 3 is therefore not settled by computation. The positive-control failure says a stronger encoding or a proof is needed, not more solver time.

**Later the same day: a third lemma (pencil lemma for two H terms; `numerics/sat_w3/STATUS.md` §(iii)).** For any two H terms, rank_{14|23}(X₃ − H₁ − H₂) ≥ 16. The proof works over the algebraic closure:
- Take the Kronecker form of the pencil (N₁ᵀ, N₂ᵀ). It gives, for every m, an m-dimensional Q with dim(N₁ᵀQ + N₂ᵀQ) ≤ m.
- The substitution count then gives rank ≥ m(8 − m) = 16.

This closes (2,0,2,3) and (2,0,3,2). **15 of 35 classes are now closed and 20 remain open.** A further generalization handles three H terms: two of them share the pencil-adapted Q, and the third adds at most m. This also closes (3,0,1,3), so **16 of 35 classes are closed and 19 remain open.** The question r(X₃) ≤ 7 is still open. Small-n exhaustion supports the stronger conjecture dim K ≤ n(n+1)/2 for two H terms (`HTERM2-SMALL.md`).

**Lemma (ii) for all w (later the same day).** Triangularize N over the algebraic closure. The equations W_{ji} = (WN)_{ij} for i < j then make every lower entry of W a linear function of the upper triangle, so dim{W : Wᵀ = WN} ≤ n(n+1)/2 for every n and every field. Hence rank_{14|23}(X_w − H) ≥ 2^w(2^w − 1)/2 for all w. The exhaustive enumeration (n ≤ 8) is now a check rather than the proof (`numerics/sat_w3/STATUS.md` §(ii), `hkernel_general_proof_check.py`). The triangular step is kernel-checked in `lean/HKernelTriangular.lean` (Mathlib only, standard axioms); the reduction to triangular N is on paper.
