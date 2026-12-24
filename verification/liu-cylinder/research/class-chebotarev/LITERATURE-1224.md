# Recent work bearing on the crossing obstruction (survey, 24 December 2026)

Sources were read through web fetches. Quotes and details are as reported from the read portions; where a reader saw only part of a paper, this says so. **[OpenAI]** marks work that is OpenAI's or rests on OpenAI's tensor geometry. "AI" notes each source's own disclosure.

## What was found

| Source | AI involvement (as disclosed) | What it gives | Rests on |
|---|---|---|---|
| Wang–Cao–Li–Gao, "Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors", arXiv 2611.37796 | none disclosed in the read text; Lean repo `MechMath/tensor-rank` | Prop. 3: every *realizable* spectral pseudometric d_φ(i,j) = log₂ φ(E_ij(2)) satisfies **Ptolemy's inequality** d(a,b)d(c,e) ≤ d(a,c)d(b,e) + d(a,e)d(b,c). Even cycles C_m have exponent equal to the total weight; odd-cycle formulas | **[OpenAI]** CAT(0) embedding of spectral pseudometrics (cited as OpenAI 2026a) |
| Eto, "The Integers We Thought We Knew", arXiv 2612.39031 | "All proofs ... produced and cross-checked with AI tools" | Thm 3.3 (from Alpöge's development): **quadrilateral inequality** d(a,c)² + d(b,e)² ≤ d(a,b)² + d(b,c)² + d(c,e)² + d(e,a)² for flats. **Prop. 5.1 (classical):** if X ≡ B (mod M) and rk B = s, every k×k minor of X is divisible by M^{max(k−s,0)}, so M^{r−s} ≤ ‖X‖^r. Alpöge's existence step uses a "parity argument" | Alpöge's flats (Thm 3.3); Prop. 5.1 is elementary |
| Eto, "Reading OpenAI's Proof of the ERH", Hexagon 2612.01637 | "Primarily AI-generated text" (Claude Opus 5.5 in Claude Code, reviewed by ChatGPT/Codex) | Reader's guide. OpenAI's proof is a two-sided bound on one quantity e(T): an upper bound from analytic arithmetic, and a lower bound "a construction in convex and spectral geometry together with base-q digit arithmetic". Authors re-ran the Lean checks; did not verify paper-to-Lean correspondence | **[OpenAI]** |
| Chen, `dyadic-four-cycles` (GitHub, 24 Dec 2026) | "extensive AI assistance"; "OpenAI Codex assisted" | Equivalence of the Alpöge–Anonymous–Claude dyadic four-cycle bound with ¬CrossingRule. Rate √2−1 (Thm 2.2, Prop. 5.1). **Fixed split, exact:** J ≥ 2^{2max(u,v)} via det(I+2C) odd (zero error only) | Rate and positive-error results use "ATG" (**[OpenAI]**). The fixed-split determinant argument is elementary |
| Zhu–Ren–Liu, "Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank", arXiv 2612.31998 | none disclosed in the read text | **Exact two-cut region** over any field. The crossing [a=c][b=d] is their case u = v = 0, t = z = 1. A decomposition X_J + X_K with rank_J ≤ d^{a+o(1)}, rank_K ≤ d^{b+o(1)} exists iff a ≥ 2, or b ≥ 2, or a² + b² ≥ 4 (least common exponent √2, Naslund's crossing problem). Fixed-error (Frobenius / correlation) version over ℝ, ℂ | Lower bound (Lemma 2.1) is a **Euclidean construction with Strassen-type spectral points** cited from their [8], which answered Naslund's problem; not purely linear-algebraic |
| Askianakis, "Recombining earlier mathematics in an AI-assisted proof", arXiv 2612.00887 | about the Alpöge–Claude proof | Historical census of the Alpöge–Claude RH proof. Flags "a shared weighted prime-power estimate" | n/a |

Not read: Draconitic Research, "An alternative proof of the ERH for Dedekind zeta functions" (server errors). The Christandl–Lucia–Vrana–Werner tensor-network-rank paper (arXiv 1809.08185) was found but not read for the square case.

## What follows for our work

**1. The edge-cut mixtures are not spectral (comparison only).** Our δ_θ = θδ_{12|34} + (1−θ)δ_{14|23} has d₁₃ = d₂₄ = 1, d₁₂ = d₃₄ = 1−θ and d₂₃ = d₄₁ = θ.
- Ptolemy needs 1 ≤ (1−θ)² + θ². That holds only at θ ∈ {0, 1}, where the gap is 0.
- Alpöge's quadrilateral inequality needs 2 ≤ 2(1−θ)² + 2θ², with the same verdict.

So under **[OpenAI]**'s CAT(0) theorem (or Alpöge's flats), no nontrivial mixture is spectral. The reviewer's θ = ½ route is closed, and WITNESS §5(b) and DIVERSITY-NOTES are updated. The w = 3 SAT run remains useful as data on exact F₂ rank, not as a spectrality test.

**2. Ptolemy caps what spectral geometry can give on the square.** With symmetric sides s and diagonals D, Ptolemy gives D ≤ √2·s. The Euclidean square (mean width, gap √2−1) satisfies it with equality. Any spectral price drawn from the Dottie / quaternion geometry would have to be Ptolemaic, i.e. a CAT(0) configuration. The quaternion corners ±i, ±j already are one. What the spire would still need is *spectrality*, as before.

**3. Exact rank, and why the wall is the same.**
- Zhu–Ren–Liu's region gives this: if X_w is a sum of r = N^ρ four-cycle terms, assign each term to its cheaper edge cut (rank ≤ N there). Both budgets are then ≤ ρ+1, so 2(ρ+1)² ≥ 4, i.e. **ρ ≥ √2 − 1: r ≥ 2^{(√2−1−o(1))w} exactly**, over any field.
- That is our own corollary of their theorem, not checked against their text. It uses their spectral-point lower bound.
- So even the *exact* exponential bound currently comes from Euclidean spectral points. This matches DIVERSITY-NOTES: cut and quantum functionals give no gap.

**4. The elementary parts are already in Nick's repository, in stronger form.**
- Chen's fixed-split determinant bound handles zero error only.
- Nick's `CylinderCut.one_cut` / `CylinderRectangle` handle the positive-error modular regime with N^6-height integer tests, without any tensor geometry. For a fixed split (u,v), the rectangle condition 2r·L(s) ≤ N² at s = 0 or s = 2w separates whenever r ≤ 2^{2max(u,v)−1}.
- So Nick's cylinder already proves the robust fixed-split exponential bound. `CylinderScale.linear` (2w+1 < 6r) and the block-factorized `mixed-cuts` results go further.
- The open case is unchanged: varying splits, dense lists.

**5. Classical tools worth adding.**
- Eto's Prop. 5.1 (modular minor divisibility) turns a modular low-rank approximation into a rank bound. It is the mechanism behind the odd-determinant steps in Chen and in Alpöge's parity argument (Liu's Lemma 84.1).
- It is elementary and could be formalized from scratch. Its natural partner is Nick's integer-test framework (`CylinderSeparation`).

**Summary.** No independent varying-split proof of the crossing obstruction appeared. Every exponential bound for varying splits goes through Euclidean (mean-width) spectral prices: OpenAI's ATG, the CAT(0) embedding, or Alpöge's flats. The elementary parts (fixed split, parity, modular minors) match or are weaker than what Nick's cylinder-crossing modules already prove. Our two-sided tests and the reflexivity criterion (WITNESS §6–§8) remain a separate, non-spectral line of attack on the dense lists.

## Sources
- Wang, Cao, Li, Gao, https://arxiv.org/abs/2611.37796
- Eto, https://arxiv.org/abs/2612.39031
- Eto, https://hexagonmath.org/abs/2612.01637
- Chen, https://github.com/yxchen-leo/dyadic-four-cycles
- Zhu, Ren, Liu, https://arxiv.org/abs/2612.31998
- Askianakis, https://arxiv.org/abs/2612.00887
