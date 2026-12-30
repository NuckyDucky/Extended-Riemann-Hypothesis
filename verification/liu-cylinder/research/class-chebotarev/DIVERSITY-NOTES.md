# Spectral diversities and the four-cycle crossing

*24 December 2026. Notes on Bryant and Tupper, "Euclidean Tensor Geometry and Diversity Theory" (arXiv:2612.34058v1, 21 Dec 2026), applied to the crossing count and the four-point gap target. Anything that uses OpenAI's Euclidean-price theorem is marked **[OpenAI Thm 1.1]**.*

## The dictionary

- A **semidiversity** δ is a function on finite subsets with δ(A) = 0 for |A| = 1, and δ(A∪C) ≤ δ(A∪B) + δ(B∪C) whenever B ≠ ∅. Its induced metric is d(x,y) = δ({x,y}).
- A **spectral point** φ is a function on tensors that is monotone under restriction ≼, multiplicative under ⊗ and additive under ⊕, with φ(Δ) = 2.
- By their Corollary 4, a finite semidiversity is **spectral** iff there is a spectral point φ with δ(A) = δ(X)·log₂ φ(pad_X Δ_A).
- **Liu's admissible valuations (A1–A6)** are the arithmetic analogue: approximate order ≼_a modulo ℤ in place of exact restriction ≼. Our four-point gap target E asks for one of them whose induced metric has a strict gap.
- **Cut diversities** δ_{U|V}, given by flattening rank across U|V, are spectral (their Example 2). They are classical and independent of OpenAI.
- **Mean width** is spectral by their reading of **[OpenAI Thm 1.1]**.

## A spectral lower bound for the crossing count (exact, any field over which φ is spectral)

Parties X = {1,2,3,4}.
- **The target:** X_w = (pad Δ₁₃ ⊗ pad Δ₂₄)^{⊗w}, the crossing.
- **The terms:** a four-cycle term with bond sizes 2^u on edges 12 and 34, and 2^v on edges 23 and 41, is a restriction of the network N_{u,v} = (pad Δ₁₂ ⊗ pad Δ₃₄)^{⊗u} ⊗ (pad Δ₂₃ ⊗ pad Δ₄₁)^{⊗v}. The term's four tables are the multilinear maps.
- **A sum is a restriction of a direct sum:** apply [1 1 … 1] on each party, as in their Proposition 1.

So X_w = Σ_{k≤r} T_k gives X_w ≼ ⊕_k N_{u_k,v_k}, and every spectral point gives

  φ(X_w) ≤ Σ_k φ(N_{u_k,v_k}).

With δ spectral via φ (Corollary 4), write g(δ) = [δ₁₃ + δ₂₄ − max(δ₁₂ + δ₃₄, δ₂₃ + δ₄₁)] / δ(X) for the normalized four-point gap. When u + v ≤ w,

  **r ≥ 2^{w·g(δ)}.**

So **any spectral diversity on four points with a strict four-point gap gives an exponential lower bound on the exact four-cycle rank of the crossing.** This is the exact, field-level shadow of (M), and of the bridge NoCrossing ⇒ (M).

### What this gives today
- **Classical spectral points (cut and flattening ranks, quantum functionals on singleton cuts):** every one has g ≤ 0. Single cuts give g = 0, which matches our finding that flattening alone gives only r ≥ 2.
- **Mean width [OpenAI Thm 1.1]:** put 1, 2, 3, 4 at the corners of a unit square in cyclic order. The diagonals are 13 and 24, so δ₁₃ = δ₂₄ = √2, every side is 1, and δ(X) = W(square) = 2 (perimeter/2 under the normalization that makes pair values Euclidean). So g = (2√2 − 2)/2 = **√2 − 1 ≈ 0.414**, which gives r ≥ 2^{0.414w} over every field the theorem covers. This is Liu's square again, normalized gap √2 − 1. It is consistent with our exact F₂ values, r = 2 at w = 1 and r = 4 at w = 2.
- **Our S₄ class-address metric** is Euclidean, with squared 3-volume 28. Its mean-width diversity is therefore spectral **[OpenAI Thm 1.1]** and has gap 0.087. Without OpenAI's theorem, whether it extends to a spectral diversity is open. This is our question X, and their §7 item 4 (no known characterization of spectral diversities).

### Consequences for the open questions
1. **Rank 2^w for every w:** a spectral-point proof would need g(δ) = 1. The triangle inequality for diversities gives δ₁₃ + δ₂₄ ≤ (δ₁₂ + δ₃₄) + (δ₂₃ + δ₄₁). So g = 1 would need δ(X) to equal the gap. **Correction (24 December, reviewer item 18):** the edge-cut mixture δ_{1/2} = ½δ_{12|34} + ½δ_{14|23} achieves exactly that as a diversity (gap 1, δ(X) = 1). Whether it is *spectral* was open this morning. By comparison with OpenAI's CAT(0) / Ptolemy theorem (and Alpöge's quadrilateral inequality), it is **not**: Ptolemy fails for every 0 < θ < 1 (LITERATURE-1224.md §1). Exact rank 2^w for all w is therefore not reachable through a spectral diversity on these four points. Separately, Zhu–Ren–Liu's two-cut region gives an exact rate √2−1 (LITERATURE-1224.md §3).
2. **E and X in diversity terms:** E asks for an arithmetic, mod-ℤ analogue of a spectral diversity with strict gap. The exact version exists via mean width [OpenAI]. The arithmetic step, making prices respect ≼_a, is supplied by OpenAI's NoCrossing, which is one sufficient route (not shown to be the only one).
3. **Their Theorem 5,** ω = sup over three-point spectral diversities of (sum of pair values)/(triple value), has a four-point analogue here: the best rate c with r(X_w) ≥ 2^{cw} asymptotically is at least sup over spectral δ of g(δ). A Strassen-duality argument would be needed for equality.

## Status
- The bound r ≥ 2^{w·g(δ)} is an elementary consequence of the spectral-point axioms. It is written here, not yet in Lean.
- The √2 − 1 rate uses [OpenAI Thm 1.1].
- Nothing here proves NoCrossing or the arithmetic (mod-ℤ) bound.
