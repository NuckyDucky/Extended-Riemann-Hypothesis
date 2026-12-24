# Liu, Parts V-IX: tensor valuations, global ranks and local lattices, the four-variable estimate, residue filtrations, simultaneous choices

Source: B. Liu, "On a complete written proof of the Extended Riemann Hypothesis for Dedekind zeta functions" (Hexagon 2612.04369v1). OCR chunks c0300-c1200. Range: Part V (Sections 50-69, printed pp. 312-454), Part VI (Sections 70-82, pp. 455-583), Part VII (Sections 83-91, pp. 584-714), Part VIII (Sections 92-108, pp. 715-984), Part IX (Sections 109-114, pp. 985-1221). Page numbers are printed numbers (PDF index + 1). For context, Sections 32-33 (pp. 197-203) were also read, because Parts V-IX discharge the inputs stated there.

How this was read:
- All section and subsection openings were read, from a digest that pulled every heading plus every Lemma, Proposition, Theorem and "Arithmetic input" statement.
- Proofs were read in full for: 50 (all), 51 (Prop. 51.1, Lemma 51.A), 52.1, 52.5, 53 (all), 54.1-54.5, 60.1-60.3, 63.1-63.2, 69, 83 (all), 84.1, 85.2-85.3 (Prop. 85.1), 91.6-91.7 (Lemma 91.A, Prop. 91.1, Lemma 91.B, Thm 91.2, Cor. 91.3), 114.1, 114.3 (partly), 114.39-114.40.
- Proofs in Sections 55-59, 61-62, 64-68, 70-82, 86-90 and 92-113 were skimmed or read only at the statement level. Claims about those sections come from their openings and statements, and are marked "(statement level)" where it matters.

Labels:
- **[TG]**: OpenAI-style arithmetic tensor geometry. This means admissible valuations or prices on tensors, the four-point (non-tree) gap, the crossing obstruction, the plane valuation, or the adelic comparison of one global tensor value with prime tensor values.
- **[TG-ind]**: indirect. The section is linear algebra or probability, but it exists to carry a tensor-geometry quantity (the planar valuation F or its prime infima F_p) into ranks and heights.
- **[EL]**: elementary or classical. Covers linear algebra over Z, Z_p and F_p, lattices and lengths, Gaussian laws, entropy, Farkas, compactness and ultrafilters, circuits and routing, expander spectra, Behrend sets, CRT.

---

## (a) Overview: from tensor valuations to Corollary 114.40, in order of dependence

### 0. What has to be supplied
Parts I-IV reduce ERH (Input 1.1) to a comparison of two heights on one common dataset. That needs a **degree** on rational subspaces (h = -deg >= 0, additive, with the step bound h(U) <= b(rk U), b = binary entropy) and a **local loss** at each prime:

  L(T,S) = sum_p (log p) length_p( (TS)° / T(S°) ),

where S° is the pure (saturated) lift of S at p and T(S°) is the actual image before saturation. These must satisfy two rules, (189) and (190) (p. 202):
- (189), injective integral B: h(BV) + L(B,V) <= h(V) + rk V log max|B_ij| + sum log(1 + #nonzero in row).
- (190), coordinate projection P: h(PW) + h(W ∩ ker P) + L(P,W) <= h(W) + n log 2.

They also need **ranks**. The rank of a sum of filtration steps must follow a centered Gaussian law, (186): rk(F_x(s) ∩ F_x'(t)) = Pr{G >= s, G' >= t}, with Cov = ∫ λ_x λ_x' dh, which gives ||[X]||² = H(X).

Finally there is an **entropy bound** on the total prime loss, (188). For each test (V, x, β) with global rank integral J and local functionals J_p <= J, there are weights w_ji >= 0 (rows summing to 1) giving a supporting slope for J, and

  sum_{p in S} (log p)(J - J_p) <= sum_{ji} w_ji log(|v_ji| / w_ji) + ε.

Section 33 states these as hypotheses. Parts V-IX construct them all from **one object**: a pointwise-minimal planar tensor valuation F, together with its prime infima F_p.

### 1. Tensor order and valuations (Sections 32, 50) [TG]
- **Tensors.** These are rational arrays T on ∏_{v∈V} Y_v. S ≼ T (restriction) means S is obtained from T by rational matrices at each leg.
- **The approximate order ≼_a** (p. 197). S ≼_a T if, for every η > 0 and C' >= 1, for all large m and every real θ, at most exp(ηm) signed {0,±1}-contractions of T^{⊗m}, each divided by a power of 2, approximate θ·S^{⊗m} **modulo Z** to within exp(-C'm) entrywise.
- **Admissible valuations F(T; y).** Here y: V → P assigns legs to positions in a space P. F is zero at coincident positions. It is monotone for ≼ and ≼_a, additive under ⊗, invariant under grouping legs at a common position, and satisfies the addition rule F(S+T) <= max(F(S), F(T)) + F(D_V(2)).
- **The pair distance.** It is the value of the size-2 diagonal: d(u,v) = F(D_{12}(2); u,v)/log 2. Lemma 32.A shows d is a pseudometric and that F(D_{12}(q)) = d log q.
- **Separation, Input 32.2 (proved in Section 50).** If F(S) <= F(T) for every admissible F, then S ≼_a T. This is a Strassen-type asymptotic-spectrum duality, proved for this "modulo Z" order directly:
  - ν_B(W) = min{J : W ≼_a Δ_J B}.
  - Lemma 50.A: failure of S ≼_a T means ν_{T^m}(S^m) grows exponentially.
  - Normalized sums of b^{-j} ν_{T^j}(S^j W) give a subadditive monotone function.
  - Lemma 50.2 is a compact-convex simultaneous fixed point for the commuting maps L_U h(W) = h(UW)/h(U). It produces a multiplicative φ, and F = log φ.
- **Quantitative form (Prop. 50.3, Thm 50.4).** ν_{T^m}(S^m) = ⌈exp(m η_*)⌉, with η_* = max_F (F(S) - F(T)) over valuations with h_F <= 1. For the four-variable problem, the optimal count exponent χ equals the **maximal normalized four-point gap**:

  χ = max { g_F : h_F <= 1 },  g_F = d02 + d13 - max(d01 + d23, d03 + d12),

  and it also equals sup{δ : Input 32.1 holds with exponent δ}. By Prop. 91.1, χ >= √2 - 1. This is the Euclidean unit square: diagonals 2√2 against planar pairings 2, normalized by h = 2.

### 2. From a four-point gap to a plane (Sections 32.3-32.4, 51-53) [TG]
- **Prop. 32.4.** Input 32.1 (the crossing lower bound) together with separation gives an admissible F on four positions with **strict gap** d02 + d13 > max(d01 + d23, d03 + d12). This is the failure of the tree (four-point) condition.
  - Mechanism (Lemma 32.3): X_n = 1_{x0=x2} 1_{x1=x3} is the tensor power of S = T_{02,13}(2^L). The two planar pairings form T = T_{01,23} ⊕ T_{03,12}. If F(S) <= F(T) for all F, then S ≼_a T. Opening the 2^m sectors then turns a comparison into few four-cycle summands, contradicting (183).
- **Section 51: adjoining segments.** Prop. 51.1 extends F to new positions Z → P, dominated by averages of pullbacks. Lemma 51.A takes dyadic midpoints and completion, giving a geodesic space with |F(T;y) - F(T;y')| <= Σ d(y_v, y'_v) log|X_v| (309).
- **Section 52: tensor inequalities for the metric.**
  - The rank bound (310) says a 4-leg tensor of flattening rank R costs at most (log A)(ap + cp') + (log B)(bp + ep') + (log R)pp'.
  - The symmetric-power identity for 1_{x=z}1_{y=w} gives 2d(b,e) <= d(b',e) + d(b,e') (311). Hence geodesics are unique (a random-walk/optional-stopping argument) and values are jointly convex along geodesics (Lemma 52.A).
  - Partition counting (Lemma 52.1, Prop. 52.2) gives an **eight-point inequality** (315). Lemma 52.B shows (315) forces the **parallelogram law** for any seminorm satisfying it.
- **Section 53: the plane.**
  - Rescale at an interior point of a segment, using an ultralimit. The tangent cone is a quadrant with a translation-invariant seminorm. The parallelogram law makes it Euclidean, N(a,b)² = a² + 2λab + l²b². The curvature inequality (319) is CAT(0)-type.
  - Prop. 53.A: the strict four-point gap forces positive altitude H >= δ(D-δ)/(D-2δ) > 0, so the cone is 2-dimensional. It yields a **homogeneous, translation-invariant planar valuation F_pl on R² with Euclidean pair distances**.
  - Cor. 53.B gives compactness and a pointwise-minimal member. Prop. 53.1 selects it by minimizing one weighted series, so that one integral test controls each comparison.

### 3. Values of planar valuations (Sections 61, 62, 69) [TG]
- **Prop. 69.1, the value of a planar diagonal.** For any homogeneous planar valuation with Euclidean distances, a diagonal reading one index at a finite set S of positions has value

  G(D_S(m)) = g(S) log m,  g(S) = ½ ∫_0^{2π} max_{p∈S} <p, u_θ> dθ = mean width = half the perimeter of conv S.

  - Upper bound: a triangle construction gives h(triangle) <= half its perimeter, and triangulation extends it.
  - Lower bound: Minkowski-sum additivity on segments, then P - P.
  - So the value is the same for every member of the family. This is what lets "all G ∈ K agree on diagonal products".
- **Section 61, copying an index.** The cost of copying a colour from legs S to a new leg q is bounded by h(S ∪ {q}) - h(S) (Lemma 61.1). There is a matching lower bound under a transitive symmetry (Lemma 61.2).
- **Section 62.** Joint convexity and half-perimeter steps bound a vertical leg plus a horizontal chain (Prop. 62.1).

### 4. The entropy allowance and the prime functionals (Sections 54-60, 63-68) [TG + TG-ind]
- **Section 60, the tensor giving the entropy allowance.**
  - Build, on balanced words of length M = 2^j, a tensor with one "vertical" leg at y_* = (0, L), one leg at y_0 = (0,0), and one horizontal leg per filtration breakpoint e at y_e = (σe, 0), with σ = √(2/M).
  - Its column counts (386) encode the entropies H_j(x_i(e)) = M·H + O(log M).
  - The global value A_F(β), (392), is a supremum over restrictions. In the double limit (j along an ultrafilter, then L → ∞) it converges to the rank integral J(V,x,β), (393).
  - The same expression with the **prime infima F_p** gives preliminary prime functionals q_p. Prop. 60.2 shows q_p <= J and the joint entropy bound (382).
- **Section 63, prime tensor values.**
  - v_p(T) is the least p-adic valuation of an entry.
  - a_p(T) is an infimum over decompositions of T of a weighted log-sum-exp of (F(T_j) - v_p(T_j)) (formula partly garbled).
  - b_p(T) = lim a_p(T^{⊗n})/n, and F_p(T) = inf_D { b_p(T⊗D) - F(D) } over diagonal products D.
  - Then -v_p(T) <= F_p(T) <= F(T) - v_p(T), and F_p(pT) = F_p(T) - 1.
  - Lemma 63.1 (congruence extraction): a cheap decomposition of T^{⊗n} gives an integral U ≡ T^{⊗n} mod p^d with F(U) <= nF(T) - η and d ≈ n(F(T) - b_p(T)).
  - Input 63.2, the **simultaneous congruence bound**, has a Liouville/product-formula shape: (1-κ) Σ_p d_p log p <= h + log R.
- **Sections 64-68: proving the congruence bound.** [TG]
  - Input 64.1 is a "quantitative Liouville property" for the minimal F. If X^n is congruent at many primes to tensors of smaller valuation, then by CRT θX^n is approximated modulo Z by D_θ = Σ_p (h_p/p^{b_p}) Y_p, and the valuation forces v - αN <= max(s, 0).
  - It reduces (Section 67) to **two opposite equalities modulo integers** (Input 67.4). A rational 4-leg tensor D with ||½P_R - D||_{R/Z} <= R^{-6} has F(D) >= (32 - o(1)) log R at the square o ± 8e_1, o ± 8e_2.
  - Section 68 proves Input 67.4 on a square grid. Almost-maximal diagonals force near-Euclidean interpolation via (319). Displacement errors are summed, counts are bounded in each cell, and Section 50 separation is redone for exact restrictions, with two truncations.
  - Sections 65-66 prove Input 64.2, contraction with prescribed outputs, by extending a valuation to indexed tensors and moving copied indices.
  - Lemma 67.1: a valuation with nearly extremal square diagonals is close to a member of K. This is why the **whole compact family K** is carried and F is chosen **pointwise minimal**.
- **Sections 54-59, from tensor values to degrees.** [TG-ind / EL]
  - Section 54 writes (189)/(190) as linear constraints on h, with l(D,S) the local length above.
    - The weighted elimination functional D(S) (Lemma 54.2) is supermultiplicative under cuts and injections.
    - Under Input 54.1 (elimination on steps is at most Σ a_i r(U_i) + b(r(U_i))), Lemma 54.3 (cycle inequality) and Lemma 54.4 rule out every inconsistent cycle.
    - Prop. 54.5 then uses finite Farkas, compactness and group averaging to give one additive height satisfying (189) and (190) on all admissible subspaces.
  - Section 55 derives Input 54.1 from the entropy bound (188) via ordered columns and triangular matrices (Props 55.2-55.4). It then gives the weighted height inequality for kernels and images (Thm 55.5), sums and intersections of flags (Thms 55.6-55.8), centering (55.10-55.13) and second moments (55.14-55.18).
  - Section 56, Lemma 56.1: **the volume of the lattice generated by a decreasing chain of pure lattices equals an integral of ranks.** "Index = integral of rank defect" is the local mechanism.
  - Section 57 recovers the common rational ranks at each prime from two-column equalities, dilation and purity. It uses Lemma 57.2, Props 57.3-57.8, and the clipping Lemma 57.7.
  - Section 58: weighted copies with divisor weights give a CLT, so pair laws become Gaussian. Prop. 58.3 is simultaneous replication.
  - Section 59 makes the subadditive q_p additive. Theorem 59.3 is an abstract additive-minorant selection on a commutative monoid with Σ_i λ_i (J - q_i) <= R.

### 5. Global ranks and local lattices (Part VI, Sections 70-82) [TG-ind / EL]
- **Section 70.** The tensor of Section 60, with real parameters (tags) on outputs and columns, defines a limiting matrix rank (448). Input 70.1 asks it to be realized by increasing subobjects U_x(h), K_y(t) in one rank space. Integrating over levels gives (393).
- **Section 71.** This realization is built by systems of linear equations: formal images X(ker A), completion at zero distance, and isometries on generated intervals.
- **Sections 72-76.** "Euclidean tags" (Input 72.1) give interpolation in the rank lattice and splitting of images (§72). They yield **Gaussian coordinates** of cuts (Section 73; Thm 73.1 is the derivative of normalized rank). Two vertical scales are compared by tensor powers (§74). A cut is recognized from positive tests via a tensor with one omitted coordinate (§75). The Euclidean model is built from letters of a chain of partitions (Section 76, Thms 76.1-76.2), which recovers (186).
- **Section 77.** Disjoint boxes give the product rule for ranks of independent systems (482), and independence of matrix outputs (Thms 77.2-77.4).
- **Section 78.** Comparison rules for prime tests (block shifts, integral changes, independent factors) give the hypotheses of Prop. 59.1. Theorems 78.3-78.4 give additive selection at fixed positions.
- **Section 79, the local space from the prime functional.** [EL] J_p on integral tests is realized by equations at prescribed precision. This builds standard lattice intervals, compares shift by one with multiplication by p, gives finite-volume completion, **closed integral subobjects and saturation** (§79.5), rank exactness, and the closed-quotient length identity (Lemma 79.2, (501)).
- **Section 80.** A quadratic (CAT(0)-type) inequality holds in the local space (Prop. 80.1). Graph ranks and ordered column losses are computed at finite precision (Thms 80.2-80.4).
- **Sections 81-82.** These pass from binary boxes to arbitrary uniform spaces, and remove a common positive translation to get **signed** filtrations (Thms 82.2-82.5).

### 6. The four-variable estimate (Part VII, Sections 83-91): proving Input 32.1 [TG + EL]
The logic is a two-way alternative. Assume Input 32.1 fails, so that (183) fails at arbitrarily large sizes.

- **Branch A, some cubic valuation violates the four-point inequality (531).**
  - The cubic order ≼_3 is ≼_a with threshold at most K_η C³. It is introduced so that comparisons survive accuracy growing along a subsequence (Prop. 83.A needs m_i/R_i³ → ∞).
  - Sections 51-53 then give a **cubic planar valuation** with Euclidean distances.
  - Section 83.5 / Prop. 91.1 rules it out with a **grid argument**:
    - Tile a κ×κ square (κ = 100) by cells, each carrying the failed approximation X_u = L_0 + L_1 + L_2 (L_2 even, L_1 tiny, L_0 a few 4-cycle contractions).
    - Contracting gives 2κ opposite equalities across the square, A ≼_3 B^{12000n} (530).
    - Their planar value 2κ²u log 2 is far larger than the Euclidean cost of the network 12000·F(B).
    - Prop. 91.1 sharpens this to the explicit inequality (658), with constants δ = 2/5, C = 1106, and any δ < √2 - 1.
- **Branch B, every cubic valuation satisfies the tree inequality (531).**
  - A metric with (531) is a nonnegative sum of cut metrics (§83.6).
  - Then X_n and permutation tensors on a binary Cayley graph have cheap dyadic expansions (Prop. 83.1). The graph uses generators {xy^T} on F_2^{a×a}, with spectral gap from a character sum (533).
  - These expansions build tables and circuits (Sections 85-90: diagonal circuit argument, word operations, network reduction, paired records, table size reduction).
  - The construction ends with a rational matrix A satisfying A ≡ ½I_N mod Z with small entries and **rank far below N/(H+n+8)**.
  - This contradicts **Lemma 84.1**: if |A_xy| <= 2^H and A ≡_{1/(16N)} ½I_N, then N <= rank(A)(H + n + 8). The proof is that det(I - 2Z) is odd, so |det(A+E)| >= 2^{-N}, and multilinear expansion bounds the determinant by the rank.
- **Theorem 91.2** (statement display lost in OCR, p. 709; reconstructed from Input 32.1 and Prop. 91.1). For every n >= 1, every 0 <= J <= 2^{2n/5} and any summands T_1..T_J of the form (182):

  max_x || 2^{-1106 n} X_n(x) - Σ T_ν(x) ||_{R/Z} > 2^{-2212 n}.

  - The proof runs the order of choices, finds one failed comparison j along an unbounded set of Z, and extracts a cubic valuation with F(S) - F(T) >= log 2 (Prop. 83.A).
  - The square case gives a four-point gap >= 1/L_0. The permutation case uses Lemma 91.B (permutation distances <= edge sum + defect), so some four points have gap >= ε_o > 0.
  - So Branch A applies, and Prop. 91.1 gives the bound at **every** size.
- **Cor. 91.3.** There is an admissible valuation on R² for the **unrestricted** order, with Euclidean distances, translation invariant and homogeneous. A fresh separation with S_5 = T_{02,13}(32) gives g_F >= 1/5, and Prop. 53.A finishes.

### 7. Residue filtrations (Part VIII, Sections 92-108) [mostly EL; TG-ind where it feeds Sections 31, 36, 48, 49]
- **Section 92** handles restriction of scalars to L by the regular representation [a]_ω.
  - Prop. 92.1: the index of multiplication by a is the field norm.
  - Prop. 92.2 covers reduction at residue embeddings ι: O → F̄_p, including ramified primes.
  - Prop. 92.A gives the sum of two integral lifts. Props 92.3-92.4 cover exceptional primes; Cor. 92.4 gives J = E Φ_*(V,w), J_p = E Φ_p(V,w).
- **Sections 93-96** do spectral resolution of residue systems over F̄_p (statement level):
  - extremal systems and orthogonal increments;
  - interpolation on P¹(F_p) and the finite projective plane, with p² + p + 1 lines;
  - descent of spectral flags from evaluations at two scales (1 and 5/4);
  - the metric of passage to grades.
- **Sections 97-108** (statement level): replication of residue flags (feeding the rotation of §48), conditional moments, the shear order, compatibility of evaluation with grading, lifting a spectral interval one digit at a time, projection and truncation of digit weight functions, recovery from two gradings, superposition, evaluation with one varying digit (§105, Input 31.1), independent extensions in the jet test (§106, Input 31.3), projection formulas for sampled weight functions (§107), and the Galois sum on disjoint coordinates (§108, giving (292) for §49).

### 8. Simultaneous choices (Part IX, Sections 109-114)
- Sections 109-113 [EL]: the complete metric on flags; subquotients and maps in the rank construction (§110, including Lemma 110.11, index at two depths); generic rank and maximal polynomial families (§111); local rays and Busemann functions (§112); and a common height with two residue spaces (§113, expanding map at infinite places, Newton interpolation of lifts).
- **Section 114.1 [TG].** Choose **one** pointwise-minimal planar valuation F for the unrestricted order (Cor. 91.3/53.B). All G ∈ K agree on diagonal products (§69).
  - **Prop. 114.A, product formula for tensors.** Write T = a·T_0 with T_0 primitive integral. Then

    log|a| <= Σ_p (log p)(F(T) - F_p(T)) <= log Σ_x |T(x)|.

    For a scalar this is the product formula; in general it is "global value minus local values is bounded by the L¹ height".
  - **Prop. 114.B.** The additive J_p from Prop. 59.1 satisfy J - C_V/log p <= J_p <= J, and Σ_p (log p)(J - J_p) <= E_V(w) <= C_V with one common w. This is the entropy bound (188), now **proved**.
- **Section 114.2, Prop. 114.1 (simultaneous ranks and pure lifts).** Assumes the matrix realization (Input 70.1), disjoint product rules, Prop. 59.1 hypotheses with the same J, and the common-chain Gaussian law. It gives **one** rational rank space with signed flags, carrying pure lifts and reductions simultaneously **for all primes**. Both spaces have mass one with the same Gaussian two-flag laws. Substitutions preserve ranks and lengths. Pure lifts preserve products and intersections with inverse images and satisfy (679), (333), (669).
- **Section 114.3, "the same sampled opposite at every place."** One finite uniform box T = (I, K), one opposite O_0 = [K] ⊕ [T]^-, and one permutation group G = ∏ Sym(I^{-1}(i)).
  - The finite rational tables for every prime p and every pair h are glued over the common variables (I, E, F), using Lemma 114.C: finitely many tables with the same first marginal are glued conditionally independently by adjoining one uniform coordinate.
  - One draw g ∈ G then serves all primes. At every chosen place, R_{ι_p}(g O_0) = g[I]_p^-.
  - So the opposite used in the comparisons of Sections 35-36 is a **single rational object whose reductions are the residue opposites at all sampled places at once**.
- **Section 114.4, field data.** Prop. 114.2 gives one rational height h_Q extending to every Galois L as h_L(S) = d^{-2} Σ_τ h_Q(e(τS)), with L_L(T,S) = d^{-1} L_Q([T]_ω, eS). It satisfies (1076)/(1077) at all finite places, the invariant splitting, and the reductions and local rays at unramified embeddings.
  - **Prop. 114.3, from the crossing inequality to the common rational model.** Under Input 32.1 the hypotheses of 114.1 hold. One replicated family J*, (J_p*) works in all arities and for every L. The recovered ranks and lengths satisfy (371). The order of limits is: word limit, vertical scale, additive selection, two averages, decoding, common translation, replication.
- **Sections 114.5-114.7.** Residue construction on grids (Thm 114.8, Cor. 114.9), fixed-place comparisons (Props 114.11, 114.13: one split prime for all comparisons), and polynomial-constraint heights (Prop. 114.15).
  - **Prop. 114.17: one height and one prime sample** for both height bounds.
  - **Prop. 114.18: finite prime sum from the grid estimates.** Given Input 32.1 and the structural rules, Input 1.1 holds with error exponent 2b + 8, A = b + b' + 3.
- **Sections 114.8-114.10.** Pure lifts are recovered from consecutive digits (Thm 114.20). Error sums over primes are controlled (114.22-114.26), with reconstruction from tests at one prime (Thm 114.27), a replication-invariant height (Prop. 114.28), chains and independent cuts (114.32-114.34), and compatibility:
  - **Prop. 114.35**: two structural conditions suffice for the two height bounds.
  - **Prop. 114.36**: both can be imposed at once for the family of 114.3.
  - **Cor. 114.39**: substitution induces an isometry of lattice completions, preserving lengths, saturation and integral images.
  - **Cor. 114.40**: **Input 32.1 ⇒ Input 1.1** for every fixed L.

**One-line summary of the chain.**
crossing bound (Thm 91.2) → strict four-point gap → Euclidean planar valuation F, chosen minimal → planar diagonals = half-perimeter (§69) → Liouville/congruence bound for prime infima F_p (§§63-68) → product formula Σ log p (F - F_p) <= log||T||_1 (Prop. 114.A) → entropy tensor (§60) turns F, F_p into the rank integral J and prime functionals J_p with Σ log p (J - J_p) <= E_V(w) (Prop. 114.B = (188)) → ranks, pure lifts, local lattices, a degree h with local loss L (§§54-59, 70-82, 114.1-114.2) → simultaneous choices at all places (114.3-114.4) → two height bounds → Input 1.1 (114.18, 114.40).

The outline's remark that "the local loss is read from the difference between the length for the pure lift of TU and that for TU°" is literally the definition l(D,S) = Σ (log p) length((DS)°/D(S°)) in Section 54 (p. 333), fed by Lemma 56.1 and Section 79.

---

## (b) Per-section list

Format: section (printed page) — goal; main statement; mechanism; label.

### Part V. Tensor valuations and degrees
- **50 Separation for the tensor order (312)** — prove Input 32.2. Statement: F(S) <= F(T) for all admissible F implies S ≼_a T. Mechanism: Strassen-type duality; failure gives exponential growth of ν, then normalized sums, then a compact convex family, then a simultaneous fixed point for L_U, giving a multiplicative φ. [TG]
  - 50.1 Calculus of integral approximations (312) — Lemma 50.1: comparisons add over direct sums (statement garbled). Mechanism: expand integral matrices in signed binary digits; real multipliers must be built into the target before truncation. [EL]
  - 50.2 From failure to a positive functional (313) — Lemma 50.A: S ≼_a T iff inf_m m^{-1} log ν_{T^m}(S^m) = 0 (formula garbled). Uses ν_B(W) = min{J : W ≼_a Δ_J B}. [TG]
  - 50.3 Multiplicativity and the logarithm (314) — Lemma 50.2, the simultaneous eigenvector: for h in a compact convex family closed under L_U, there is a multiplicative member with eigenvalue a = lim M_j^{1/j}. Mechanism: Neumann series g = Σ λ^{-j} h(U^j W), nested compact sets. Prop. 50.3: ν_{T^m}(S^m) = ⌈exp(m η_*)⌉, η_* = max (F(S) - F(T)). [TG]
  - 50.4 The exact exponent for a four-point gap (317) — Thm 50.4: χ (optimal count exponent for approximating θX_n) = max g_F over h_F <= 1 = sup δ in Input 32.1; χ >= √2 - 1. Mechanism: Lemma 32.3 sectors in one direction, and assembling contractions into a diagonal in the other. [TG]
- **51 Adjoining segments to the space of positions (319)** — Prop. 51.1: an extension to new positions dominated by weighted pullbacks (304). Mechanism: maxima in the addition rule prevent naive averaging, so build φ, u, an infimum over candidates, and a fixed point again. [TG]
  - 51.1 Dyadic subdivision and geodesic extension (321) — Lemma 51.A: geodesic extension, plus the moving bound (309). [TG]
  - 51.2 Extension with ordinary restrictions alone (322) — Lemma 51.2: same with exact rational restrictions; needed in §65. [TG]
- **52 Tensor inequalities for the metric (323)** — uniqueness of geodesics and the parallelogram law. [TG]
  - 52.1 (323) — rank bound (310); the symmetric-power identity for 1_{x=z}1_{y=w} gives (311) 2d(b,e) <= d(b',e) + d(b,e'); random-walk uniqueness of geodesics. [TG/EL]
  - 52.2 Convexity (324) — Lemma 52.A: joint convexity along geodesics (312). [TG]
  - 52.3 Simultaneous rank bounds (325) — Lemma 52.1: decompose the tensor of two equality tests into D+1 pieces, each with both flattening ranks small (sequences with weights ω(a) = Σ(2r+1)a_r). [EL]
  - 52.4 Counting multiplicities (327) — Prop. 52.2: eight-point inequality (315) (last line garbled). Mechanism: partition asymptotics (log count ~ κ√m). [EL→TG]
  - 52.5 Parallelogram law (328) — Lemma 52.B: (315) for a seminorm implies the parallelogram identity. [EL]
- **53 From the metric to the plane (328)** — the rescaled tangent cone is Euclidean of rank 2. [TG]
  - 53.1 Rescaled quadrant (328) — affine segments map to constant-speed segments. [TG/EL]
  - 53.2 Translation invariance (329) — N(a,b)² = a² + 2λab + l²b²; curvature inequality (319). [EL]
  - 53.3 Homogeneous planar valuation (330) — Prop. 53.A: a strict four-point gap gives a planar valuation with Euclidean distances, homogeneous and translation-invariant; altitude bound. Cor. 53.B: compact, with a pointwise-minimal member. [TG]
  - 53.4 Selecting by a single series (332) — Prop. 53.1: a minimizer of Σ w_j F(T_j); one integral disk test Z controls any comparison. [TG]
- **54 One degree for all rational subspaces (333)** — goal: write (189)/(190) as linear constraints on h. Uses l(D,S) = Σ log p length_p((DS)°/D(S°)), with subadditivity under composition (320). [TG-ind/EL]
  - 54.1 Elimination with weights (333) — Input 54.1: elimination value <= Σ a_i r(U_i) + b(r(U_i)). Lemma 54.2: D(W) >= D(I) + D(K) + l(P,W); D(S) + r log R + d(g) >= D(gS) + l(g,S). [EL]
  - 54.2 Adjoining a fixed summand (335) — Lemma 54.A: D(S ⊕ T) <= B_S + D(T). [EL]
  - 54.3 Cycle inequality (336) — Lemma 54.3: Y ⊕ U = S ⊕ T implies net contribution <= C(U,0). [EL]
  - 54.4 Coordinate cuts with zero contribution (337) — Lemma 54.4: the n log 2 of the identity can be removed. [EL]
  - 54.5 Separation and symmetries (339) — Prop. 54.5: a common additive nonnegative height with (189), (190), h(U) <= b(r(U)), invariant under a locally finite group. Mechanism: Farkas plus compactness plus averaging. [EL]
- **55 From the entropy bound to elimination on steps (340)** — Input 55.1 (local comparison of filtrations: purity S° ∩ p^m Λ = p^m S°, continuity of lengths, TS° ⊆ (TS)°). [TG-ind]
  - 55.1 (340) — Props 55.2-55.4: ordered-column estimate (333), derived from (188), implies Input 54.1. [TG-ind]
  - 55.2 (345) — Lemma 55.A (index of a matrix image); Thm 55.5: weighted height inequality for integral g. [EL]
  - 55.3 (356) — Thms 55.6-55.8, Cor. 55.9: sums and intersections of flags with rank added per level. [EL]
  - 55.4 (361) — Thms 55.10, 55.13, Cor. 55.11, Lemma 55.12: correcting the invariant projection. [EL]
  - 55.5 (365) — Thm 55.14 (second moments), Lemma 55.16 (relative shear), Thm 55.17, Cor. 55.18. [EL]
- **56 Lifting a decreasing chain to a local lattice (371)** — Lemma 56.1: the volume of the closed lattice generated by a decreasing chain of pure lattices is an integral of ranks. Prop. 56.2 gives Input 55.1 under compatibility. Cor. 56.3, Thm 56.4. [EL, key local mechanism]
- **57 Recovering the common rational ranks at a prime (376)** — Input 57.1 (Gaussian pair laws, distances squared add on products). Lemma 57.2: local value equals global value for two columns. Props 57.3, 57.5: two-column equality from second moments. Lemma 57.A: pure steps on a ray. Prop. 57.6: ranks at fixed precision, index estimate (371). Lemma 57.7: clipping. Prop. 57.8: from columns to subspaces. [TG-ind/EL]
- **58 Weighted copies and simultaneous Gaussian laws (389)** — Input 58.1 (preliminary realization). Lemma 58.2: CLT for divisor-weighted copies, w_{d,k} = (D_n d)^{-1/2}. Prop. 58.3: simultaneous replication in one ultralimit. [EL]
- **59 Making the prime functionals additive (394)** — Prop. 59.1: subadditive q_p become additive J_p with Σ log p (J - J_p) <= R. Prop. 59.2: one averaging formula at all primes. Thm 59.3: abstract additive minorant selection. Prop. 59.4: local axioms. [EL, but it carries the adelic sum]
- **60 The tensor giving the entropy allowance (401)** — balanced-word chain tensor with vertical leg (0,L) and horizontal legs (σe,0); counts (386). Input 60.1: upper bound (389) and copy implication (390) for all G ∈ K. Prop. 60.2: the q_p from F_p satisfy q_p <= J and the joint entropy bound. Prop. 60.A: uniform in the prime set. [TG]
- **61 Copying an index between tensor legs (407)** — Lemma 61.1 (upper bound h(S∪{q}) - h(S)); Lemma 61.2 (transitive action gives a lower bound). [TG]
- **62 A vertical leg and a horizontal chain (410)** — Prop. 62.1: half-perimeter increments bound the chain value; feeds (389)/(390). [TG]
- **63 Prime tensor values and congruences (412)** — defines a_p, b_p, F_p (407). Lemma 63.1 (congruence extraction). Input 63.2 (simultaneous congruence bound). Prop. 63.3: 63.2 implies (391), and F_p is subadditive, agrees with F on diagonals, F_p(pT) = F_p(T) - 1. Lemma 63.A: factorial powers. [TG, adelic]
- **64 From modular approximants to the simultaneous bound (417)** — Input 64.1 (quantitative Liouville property), Input 64.2 (contraction with prescribed outputs). Lemmas 64.3-64.4: box of (m+1)^d copies, boundary small. Prop. 64.5: 64.1 + 64.2 imply 63.2. [TG]
- **65 Contractions and extensions of a valuation (423)** — Lemma 65.1: extension to indexed tensors with upper bounds, by §50 separation. Copying an internal index (65.2). Smallest position sets (65.3). [TG]
- **66 Contraction by moving copied indices (427)** — proves Input 64.2. Lemma 66.1 (lower bounds at caps), exchanging copies; Lemma 66.A (one power for the compact family). [TG]
- **67 A nearly extremal square and a uniform comparison (435)** — Lemma 67.1: square diagonals near 32 put f near a member of K. Lemma 67.2, Prop. 67.3. Input 67.4 (two equalities modulo integers, F(D) >= (32 - o(1)) log R). CRT deduction of Input 64.1. Thm 67.6: uniform constant C = 240000/min(1,α,δ)². [TG]
- **68 The square grid for two equalities (445)** — proves Input 67.4 by grid interpolation, displacement sums, prescribed counts, exact restrictions, and two truncations. [TG]
- **69 The value of a planar diagonal (452)** — Prop. 69.1: G(D_S(m)) = g(S) log m (mean width). [TG]

### Part VI. Global ranks and local lattices
- **70 From weighted tensors to the rank integral (455)** — Input 70.1 (realization of matrix ranks). Integration over levels gives (393). Prop. 70.A: uniform on compact shift sets. Prop. 70.2: marginal masses. Prop. 70.B: block-triangular rank law (459). [TG-ind]
- **71 A realization by systems of linear equations (463)** — formal images of kernels, ambient space, zero-distance completion. Lemma 71.1 (rank subtraction); Lemma 71.A (isometry on generated intervals). [EL]
- **72 Interpolation in the rank lattice (469)** — Input 72.1 (Euclidean tags, log-convexity). Lemma 72.2 (finite meet approximation); Lemma 72.A (splitting at symmetric tags). [TG-ind]
- **73 Gaussian coordinates in the finite interval (474)** — simultaneous cuts; joint Gaussian law via moment generating function (470); transfer from nonnegative rays. Thm 73.1: derivative of the normalized rank. [EL]
- **74 Comparing two vertical scales (481)** — Lemma 74.1, tensor powers of an intersection. Prop. 74.2: recovery of a cut from positive tests. [TG-ind]
- **75 A tensor with one omitted coordinate (488)** — value of a missing factor; moving the index; dilation and reflection. Prop. 75.1: simultaneous limit for reflected columns. [TG-ind]
- **76 The Euclidean model and comparable partitions (495)** — Input 72.1 verified for independent letters. Thm 76.1: restriction of a letter read at several positions. Thm 76.2: rank approximation on different rays. Recovers (186). [TG-ind]
- **77 Disjoint boxes (504)** — Lemma 77.A (balanced alphabets); Prop. 77.B (dimension of independent systems, S ⊙ T); Prop. 77.1; Thms 77.2-77.4 (independence of outputs, strip identity). [EL]
- **78 Comparison rules for the prime tests (519)** — Prop. 78.1 (block shifts), Lemma 78.A (integral changes), Cor. 78.2 (independent factor), Thms 78.3-78.4 (additive selection by repeated blocks / at fixed positions). [TG-ind]
- **79 The local space from the prime functional (533)** — precision per coordinate, standard intervals (Lemma 79.A), shifts equal multiplication by p, finite-volume completion, **closed integral subobjects and saturation**, Lemma 79.1 (addition of closed subobject), rank exactness, **Lemma 79.2 (length of a closed quotient)**, Lemma 79.3, Thm 79.4. [EL]
- **80 The quadratic inequality in the local space (545)** — Prop. 80.1 (local quadrilateral inequality); Thms 80.2-80.4 (graph ranks, ordered column losses, kernels at two precisions). [EL]
- **81 From binary boxes to finite uniform spaces (555)** — Lemma 81.1 (uniformity in shifts and the prime); permutation invariance via maximal coupling. [EL]
- **82 Removing a common positive translation (558)** — Lemma 82.A; Prop. 82.B (limit on successive quotients); Lemma 82.C; Prop. 82.1 (equivariant binary decoding); Thms 82.2, 82.3 (prime degrees invariant under independent factors; simultaneous convergence of prime deficits); Prop. 82.4, Thm 82.5 (independence of constrained images). [EL/TG-ind]

### Part VII. The four-variable tensor estimate
- **83 The quantitative four-point alternative (584)** — two approximation statements to be shown incompatible. [TG]
  - 83.1 Cubic threshold (584) — ≼_3; Prop. 83.A (separation at a sequence of powers when m_i/R_i³ → ∞); Prop. 83.B (single multiplier per precision, formula (526) garbled). [TG]
  - 83.2 (587) — failure gives X_u = L_0 + L_1 + L_2 (528), with C = 1106. [EL]
  - 83.3 (588) — grid with κ = 100; random-rounding placement in a fixed point set Λ (529). [EL]
  - 83.4 (588) — error suppression; 2.08uN bits. [EL]
  - 83.5 Excluding a cubic plane (590) — A ≼_3 3B^{12000n} (530); 20000 log 2 > 12000 gives a contradiction, so every cubic valuation satisfies the tree inequality (531). [TG]
  - 83.6 (591) — Prop. 83.1: under (531), dyadic expansions for the 4-cycle and for permutations on F_2^k. Tree metric = sum of cuts; Cayley expander on rank-one matrices. [TG/EL]
- **84 Ranks and truncated dyadic evaluation (594)** — **Lemma 84.1** (terminal rank inequality N <= rank(A)(H+n+8)); partial sums in a Laurent ring; Lemma 84.A (interpolation on support); products of state matrices (544). [EL]
- **85 The diagonal argument for circuits (599)** — words and addresses; exact expression (547); Prop. 85.1 (three circuit comparisons incompatible: one circuit U for all codes, chosen after the table, gives A ≡ ½I with small rank); programming; signed sums; routing (Lemma 85.A). [EL]
- **86 From signed contractions to word operations (617)** — Lemma 86.A, Lemma 86.1 (common table for the four-cycle), two cuts of the square, Lemma 86.2 (common table for translations). [EL]
- **87 Reducing the number of sites in a word network (626)** — energy (578), Lemma 87.1, symmetry and grouping, strict energy decrease from two cuts, Lemma 87.A (balanced integral paths), iteration constants C_1 = 72, C_2 = 13836. [EL]
- **88 Two applications of the network reduction (650)** — Lemma 88.1 (common table for every code), auxiliary sum (610), exceptional copies, Lemma 88.A. [EL]
- **89 A rank bound for paired records (665)** — two factorizations of the word square (crossing on four arguments), rank bounds for corrections, packing, routing, Lemma 89.A, Lemma 89.1. [EL]
- **90 Reducing the size of a table (682)** — cancellation at a missing side, stable sorting (Lemma 90.A), Lemma 90.1. [EL]
- **91 Simultaneous choice of the parameters (688)** — order of choices, heights and tables, size bounds, substitutions, closing the contradiction. [EL]
  - 91.6 (700) — Lemma 91.A (4-leg diagonal on a cycle with Σ log m_i ≈ 2 log R, via a Behrend sphere set for a_0 + a_1 + a_2 = 3a_3); **Prop. 91.1** (a cubic Euclidean plane implies (183) with δ = 2/5, C = 1106, and any δ < √2 - 1, via (658)). [TG + EL]
  - 91.7 (707) — Lemma 91.B (permutation distances vs four-point defect on an expander); **Thm 91.2**; **Cor. 91.3** (plane for the unrestricted order). [TG]

### Part VIII. Scalar extension and residue filtrations (statement level except §92)
- **92 Restriction of scalars and reduction (714)** — Props 92.1-92.4, 92.A: regular representation, field norm index, reduction R_ι, integral sums, exceptional primes, Gaussian formulas for J, J_p. [EL]
- **93 From extremal systems to a spectral resolution (728)** — Input 93.1, Lemma 93.2, Lemma 93.A, Props 93.3-93.7, Lemma 93.B, Input 93.8: spectral decomposition used in §48. [EL]
- **94 Interpolation on the finite projective plane (753)** — Lemma 94.1, Props 94.2-94.6, Lemmas 94.4, 94.A, Thm 94.7. [EL]
- **95 Recovering spectral flags from evaluations (776)** — Prop. 95.A, Lemma 95.B, Prop. 95.1, Lemma 95.2 (two scales), Lemma 95.3, Cor. 95.4, Props 95.5-95.9. [EL]
- **96 The metric of passage to grades (805)**; **97 Replication of residue flags (817)** — links Prop. 58.3 to the rotation of §48; **98 Two conditional moments of the rank weights (825)**; **99 Metric product and shear order (839)**; **100 Compatibility of evaluation with grades (849)**; **101 Lifting a spectral interval one digit at a time (856)**; **102 Projection and truncation of digit weight functions (868)**; **103 Recovering a flag from two gradings (874)**; **104 Comparison of intervals and superposition (895)**; **105 Evaluation with one varying digit (904)** — Input 31.1; **106 Independent extensions in the jet test (924)** — Input 31.3; **107 Projection formulas for sampled weight functions (959)**; **108 The Galois sum on disjoint coordinates (981)** — gives (292) from (482) and (667). All [EL], serving Parts III-IV.

### Part IX. Simultaneous realization of ranks and heights
- **109 Complete metric on flags (985)** [EL]. **110 Subquotients and maps (986)** [EL], incl. Lemma 110.9, Cor. 110.10, Lemma 110.11 (0 <= l_{2m} - 2l_m ↑ [Â : A]_p), Lemma 110.A. **111 Generic rank and maximal polynomial families (1005)** [EL]. **112 Local rays and intersection degrees (1028)** [EL], Props 112.1, 112.A, Lemma 112.2 (Busemann formula). **113 Common height and the two residue spaces (1034)** [EL], Lemma 113.1, Prop. 113.3, Lemmas 113.A, 113.B, 113.4, Cor. 113.6, Props 113.7-113.8, Cor. 113.9.
- **114 Simultaneous choices (1055)**
  - 114.1 (1055) — one minimal plane F; **Prop. 114.A** (product formula for tensors); **Prop. 114.B** (common supporting weights, (188) proved). [TG, adelic]
  - 114.2 (1062) — **Prop. 114.1** (simultaneous ranks and pure lifts for all primes). [TG-ind/EL]
  - 114.3 (1079) — Lemma 114.C (gluing rational tables); **the same sampled opposite at every place**. [EL, adelic coherence]
  - 114.4 (1082) — **Prop. 114.2** (one rational height for all L, local rays); Lemma 114.D; **Prop. 114.3** (crossing inequality to common rational model). [TG-ind]
  - 114.5-114.6 (1109-1151) — Props 114.6, 114.11, 114.13, 114.15; Lemmas 114.7, 114.12; Thm 114.8; Cor. 114.9. [EL]
  - 114.7 (1151) — Lemma 114.16; **Props 114.17, 114.18** (Input 1.1 with exponent 2b+8). [EL]
  - 114.8 (1169) — Lemma 114.19, Thms 114.20, 114.25-114.27, Props 114.22, 114.24, 114.28, 114.29, Lemma 114.23, Cor. 114.30, Lemma 114.31. [EL]
  - 114.9 (1196) — Props 114.32-114.33, Cor. 114.34; **Prop. 114.35**. [EL]
  - 114.10 (1205) — Lemma 114.E, **Prop. 114.36**, Lemma 114.37, Thm 114.38, **Cor. 114.39**, **Cor. 114.40**. [EL; TG only through 114.3]

---

## (c) Mechanisms that could have a cylinder reading (proposals)

These are proposals only. None has been checked.

**P1. Liu's X_n is the cylinder crossing tensor; his two "planar pairings" are the two non-crossing readings.**
- Liu ↔ cylinder: X_n(x) = 1_{x0=x2}1_{x1=x3}, compared against T_{01,23} ⊕ T_{03,12}, corresponds to tr(E_{αβ}E_{δγ}) = 1_{α=γ}1_{β=δ} built from the twelve-class dual rows, compared against the two "turn-row" pairings (RootedPrice.nonTree uses exactly pair(0,2,1,3) vs max(horiz, vert)).
- Why: the identification is exact at the level of indices.
- Test: write the cylinder's twelve-class reading of tr(E_{αβ}E_{δγ}) as a 4-leg tensor over the S₃×(Z/12)^× alphabet. Check that, after the injective code of RootedPrice.Fit, it is X_w up to reindexing. Then Liu's Lemma 32.3 sector-opening applies verbatim.

**P2. The four-point gap g_F as a cylinder fee.**
- Liu ↔ cylinder: g_F = d02 + d13 - max(d01 + d23, d03 + d12) corresponds to the quaternion-paint fee 𝒜 = min(P, N) at a join.
- Why: the paint charges "price = P" for one pairing and a cancellation fee for the other. A strictly positive non-tree gap is exactly what a tree (dyadic) metric cannot produce: Liu §83.6 shows tree metrics are sums of cuts. The non-tree ingredient in the paint is the pure-quaternion contrast at joins.
- Test: define d(u,v) on the four quaternion corners as the paint price of the 2-letter diagonal between corners u and v. Compute g on (1, i, -1, -i) and on (i, j, -i, -j). Positive g is the cylinder analogue of Prop. 32.4. Normalized g = √2 - 1 would match Liu's Euclidean square bound (Thm 50.4).

**P3. Theorem 50.4 as a cylinder "best exponent".**
- Liu ↔ cylinder: χ = max g_F/h_F equals the optimal count exponent for approximating θX_n mod Z. On the cylinder, the corresponding quantity is the best D in Fit(A,D,w), read as 1/D ≈ admissible exponent.
- Why: Liu proves χ >= √2 - 1 ≈ 0.414. So any D with 1/D < 0.414 (D >= 3) is blocked at every large width, given the Euclidean plane.
- Test: compute numerically, for small w, the least r for which a Fit exists with tiny coefficients (an integer-programming toy). See whether log₂ r / w approaches a constant near 0.414.

**P4. Prop. 69.1 (diagonal value = half-perimeter) as the cost of reading one Frobenius class at several slots.**
- Liu ↔ cylinder: G(D_S(m)) = g(S) log m, with g = mean width of conv S, corresponds to the cost of a reader that copies one class label to several fixed slots of the regular action.
- Why: Liu's "copying an index" (§61) is exactly what the word reader does when the same letter feeds several slots.
- Test: place the S₃ fixed slots or quaternion corners as points in the plane via the cylinder's cross-section. Check whether the cylinder's price of the k-slot diagonal scales like the half-perimeter of their hull. For three slots at triangle vertices this is half the triangle perimeter (Liu's three-point construction, p. 453).

**P5. The tensor product formula (Prop. 114.A) as the lattice-index identity.**
- Liu ↔ cylinder: log|a| <= Σ_p (log p)(F(T) - F_p(T)) <= log ||T||_1 corresponds to log det T / N = Σ_p I(p)(p-1) log p/(2p²).
- Why: both say "a global size equals (or bounds) a sum over primes of log p times a local defect". Liu's F - F_p is the p-adic loss of the cheapest decomposition. The cylinder's I(p) is a local index read from Frobenius-marked primes.
- Test: for a two-leg tensor (a matrix T), F_p should reduce to Smith-normal-form data (v_p of elementary divisors) and F to a log-rank-type quantity. Compute Σ (log p)(F - F_p) for the twelve-class matrix M = Q⊗A₃ and its integer rescalings, and compare with log det. The 24 in u_a = m_a v_a/24 makes p = 2, 3 the only nonzero terms. That is a small exact check.

**P6. The local loss l(D,S) as the cylinder's pure-lift index.**
- Liu ↔ cylinder: l(D,S) = Σ_p (log p) length_p((DS)°/D(S°)), the "pure lift of TU vs TU°", corresponds to the index of the image of an integer reading matrix inside its saturation, per prime.
- Why: Lemma 56.1 (volume of a lattice from a decreasing chain = integral of ranks) is the same shape as "index = Σ over windows of rank defects". The dyadic windows x/2 <= p < x form a decreasing chain in log x.
- Test: take the cylinder's window reading as an integer matrix V (rows = windows, columns = class slots). Compute the saturation index of V·Z^k at each prime and compare with Σ_window (rank defect)·log p. Check whether Liu's (320) subadditivity l(ED,S) <= l(D,S) + l(E,DS) corresponds to window refinement.

**P7. Lemma 84.1 (odd determinant) as the dyadic obstruction to a low-rank identity reader.**
- Liu ↔ cylinder: A ≡ ½I mod Z with |A| <= 2^H forces rank >= N/(H+n+8). On the cylinder, the dual rows u_a, v_b with u_a^T v_b = δ_ab form an exact rank-12 resolution of the identity with denominator 24.
- Why: Liu's terminal contradiction is that a dyadically approximated identity mod Z cannot be low rank. The cylinder's dual-row reader is a small-rank exact identity on a 12-letter alphabet, and its 2-adic part (24 = 8·3) is where a ½I mod Z reading could live.
- Test: on letter-by-letter products of words (the word reader), the identity on N = 12^w words has exact rank N. Check whether any cylinder reading with dyadic denominators 2^{-H} achieves ½I mod Z with rank << N. Lemma 84.1 says no, and this calibrates H against w.

**P8. The entropy-allowance tensor (§60) is literally a cylinder.**
- Liu ↔ cylinder: legs y_0 = (0,0) and y_* = (0,L) on a vertical axis, plus horizontal legs y_e = (σe, 0) at filtration breakpoints, with σ = √(2/M). This corresponds to the log-axis (vertical) and the Frobenius cross-section (horizontal).
- Why: the value of this tensor in the double limit is the rank integral J. The horizontal scale σ ~ M^{-1/2} cancels the √M growth of entropies (the c_j(x) term). That is a central-limit normalization, which is also how cylinder window sums fluctuate.
- Test: build the chain tensor (385) for the partition filtration "Frobenius class of p in window k". Compute its column counts (386) from actual prime counts per class per window, and compare h_e - h_0 with the cylinder's signed volumes.

**P9. The Gaussian rank law (186) as the window-to-window covariance of signed volumes.**
- Liu ↔ cylinder: rk(F_x(s) ∩ F_x'(t)) = Pr{G >= s, G' >= t} with Cov = ∫ λ_x λ_x', and ||[X]||² = H(X), corresponds to the joint law of normalized signed volumes P - N for two class readings across dyadic windows.
- Why: Liu needs a Gaussian law on ranks and derives it from replication and CLT (§58, §73). The cylinder has natural replication (many windows), and class readings are orthogonal by character orthogonality, matching the orthogonality of independent observations.
- Test: numerically compute, for the twelve classes, the empirical covariance of (P - N)/√(window mass) across windows and compare with ∫ λλ for the corresponding entropy profiles (a few hours of numerics with existing prime tables).

**P10. The grid of four-leg cells (§83.3) and the quaternion paint's dyadic tree.**
- Liu ↔ cylinder: Liu's grid of cells carries X_u = L_0 + L_1 + L_2. Its contraction propagates letters straight across rows and columns (opposite equalities), and the even part L_2 is killed mod 2^d. This corresponds to the paint's joins on a dyadic tree with pure-quaternion contrast. Fees (cancellations) correspond to Liu's L_2 (even, vanishes mod 2) and L_1 (tiny) pieces.
- Why: Liu's count "contraction value of A is 2κ²u log 2 while network cost is <= 12000 F(B)" is a price-vs-fee balance: area against perimeter. The paint computes price = P and fee = 𝒜.
- Test: express one paint join as a 4-leg cell. Check whether the paint's fee vanishes on the "even" part. Check whether the paint over a 2^k × 2^k tile has price scaling with area and fee with perimeter, the scaling Liu's contradiction needs.

**P11. The tree inequality versus the cut decomposition (§83.6, Lemma 91.B) and the dyadic window tree.**
- Liu ↔ cylinder: a metric satisfying the four-point condition is a sum of cut metrics. Permutations are then expensive against an expander (Cayley graph on F_2^{a×a} with rank-one generators). The cylinder counterpart is that dyadic windows give an ultrametric/tree structure in log x.
- Why: this predicts that any cylinder price built only from the dyadic tree satisfies (531), so it cannot by itself give a non-tree gap. The Frobenius cross-section (non-abelian S₃ action, quaternion corners) must supply it.
- Test: compute the four-point defect ε_o of Lemma 91.B for the cylinder price restricted to (a) window-only readings and (b) readings that use the S₃ cross-section. Expect ε_o = 0 in (a).

**P12. Additive selection (Theorem 59.3) as making per-window signed volumes additive.**
- Liu ↔ cylinder: subadditive q_p <= J with Σ λ_p (J - q_p) <= R, turned into additive minorants J_p with the same bound. On the cylinder, P and N per window are subadditive under merging windows, and 𝒜 = min(P,N) measures the defect.
- Why: Liu's mechanism (averaging over repeated blocks, Thm 78.3, plus compactness) is a general recipe for turning cancellation-type subadditive quantities into additive ones with a controlled total loss. That loss is exactly a fee.
- Test: apply Theorem 59.3 abstractly with M = monoid of window unions, J = P + N, q_p = per-class readings. Check whether the resulting additive minorants reproduce the paint's price/fee split.

---

## (d) Liu's Theorem 91.2 / four-point gap vs the reader's RootedPrice obstruction

Reader's Lean (`L37/source437/.../rooted/RootedPrice.lean`):
- `Fit A D w`: an injective code from labels into cylinder words. It has r <= 2^{⌊w/D⌋} binary terms t_i with integer coefficients |c_i| <= 2^{(2A+9)w}, a common dyadic factor 2^{-(A+9)w}, and for all labels a,b,d,f an integer z with

  |crossing(code a, code b, code d, code f) - Σ_i 2^{-(A+9)w} c_i tr(top·bottom) - 2^{Aw} z| <= 2^{-Aw}.

- `Obstruction := ∃ A D, 0 < D ∧ ∃ᶠ w in atTop, ¬ Fit A D w` (frequently).
- The file derives `cannot_buy`, `nonTree` (a non-tree rational price, via the two planar pairings), `plane` (an Euclidean plane price, via OAI `Schanuel.Cube.Geodesic.plane`) and `laws` (TensorPrice.Laws).
- `obstruction` follows from `NoCrossing`. `direct` shows that an asymptotic span gives Fit at every late width.

Correspondence with Liu:
1. **Normalization.** Divide the Fit inequality by 2^{Aw}. It says the summands approximate 2^{-Aw}·X modulo Z within 2^{-2Aw}. This is exactly Liu's (183) with C = A: multiplier 2^{-Cn}, accuracy 2^{-2Cn}. So **A ↔ C = 1106**.
2. **Count.** Liu: J <= 2^{δn} with δ = 2/5. Reader: r <= 2^{⌊w/D⌋}, each term carrying an integer coefficient up to 2^{(2A+9)w}. Expanding c_i in binary multiplies the count by at most (2A+9)w + 1, which is subexponential. So 2^{w/D}·O(w) <= 2^{2w/5} for large w whenever 1/D < 2/5, i.e. **D >= 3**. The pair (A, D) = (1106, 3) is inside Liu's range. By Prop. 91.1, any δ < √2 - 1 ≈ 0.414 works with some C(δ), so D = 3 has slack.
3. **Shape of summands.** Liu's (182) summand is a four-cycle with edge bit-lengths l, l, n-l, n-l (opposite edges equal) and ±1 arrays depending on all bits of their own external variable. The reader's terms are trace products top(t)·bottom(t) of "Binary" terms through an injective code into longer cylinder words. Whether every Binary term is a contraction of the form (182) after the code, with matched edge sizes, is not visible from RootedPrice.lean alone; it lives in CylinderShop/AxisTables. **This is the one point to check** before claiming Thm 91.2 implies ¬Fit(1106, 3, w). Liu's Lemma 91.A also shows that a 4-leg diagonal on a cycle needs Σ log m_i >= 2 log R, so the edge-size bookkeeping is tight.
4. **Eventually vs frequently.**
   - Liu's Input 32.1 asks only for arbitrarily large n (frequently), the same quantifier as `Obstruction`.
   - Theorem 91.2 proves more: the bound at **every** n >= 1. So, given (3), it gives "eventually (indeed always) ¬Fit", which implies `Obstruction`.
   - Internally, Liu needs only a sequence (Prop. 83.A: m_i → ∞ with m_i/R_i³ → ∞). The cubic order exists to handle accuracy growing along such a subsequence. The every-size version comes afterwards, by applying Prop. 91.1 to the plane valuation.
   - The arithmetic application (Cor. 91.3, §114.1) uses only a sequence of sizes, via the bounded case of Prop. 83.A with q = 5530.
5. **Downstream.** RootedPrice goes Obstruction → nonTree price → plane price → TensorPrice.Laws. Liu goes Input 32.1 → Prop. 32.4 (strict four-point gap) → Prop. 53.A (plane) → Cor. 53.B (minimal member) → Props 114.A/114.B. The `nonTree` proof (contrapositive: if every price is tree-like, the crossing is bought from the pairings, contradicting `cannot_buy`) is the same argument as Liu's Prop. 32.4.
   - Liu adds the parallelogram law (Section 52) and the altitude bound (Prop. 53.A) to get a **Euclidean** plane. The reader imports this step from OAI `Schanuel.Cube.Geodesic.plane`.
   - Liu needs the **pointwise-minimal** member of the whole compact family. The reader's `laws` packages a single plane, and there is no visible minimality. Liu's Liouville step (Section 67, Thm 67.6) uses minimality, and so does Prop. 114.A.
6. **What is not in RootedPrice.** Everything after the plane: the diagonal value (§69), prime infima F_p (§63), the Liouville estimate (§§64-68) and the tensor product formula (114.A). These are presumably in AxisPrice / field_price / the product-formula module the reader mentions. Not checked here.

---

## (e) Open questions and unreadable OCR spots

### Open questions
1. **Binary terms vs Liu's (182)** (see (d)3): does every `Binary` term in CylinderShop correspond to a four-cycle contraction with opposite edges of equal bit-length? If the cylinder's terms are more general (e.g. unequal edges), Liu's Lemma 32.3 / Prop. 91.1 constants may not transfer directly.
2. **Status of internal Arithmetic inputs.** The inputs in my range are discharged as follows:
   - 54.1 ⇐ Prop. 55.4 (+ (333)).
   - 55.1 ⇐ Prop. 56.2.
   - 57.1 ⇐ §§58, 80.
   - 58.1 ⇐ Part VI realization.
   - 60.1 ⇐ §§61-62, 69 (inferred from the openings).
   - 63.2 ⇐ Prop. 64.5.
   - 64.1 ⇐ §67 + Input 67.4.
   - 64.2 ⇐ §§65-66.
   - 67.4 ⇐ §68.
   - 70.1 ⇐ §71.
   - 72.1 ⇐ §76.
   - 93.1 and 93.8: their discharge in §§93.3-96 was **not verified**.
   - Everything is assembled in Props 114.1-114.3 and 114.35-114.36. A dependency audit of exactly which inputs remain hypotheses at Cor. 114.40 would be worth doing.
3. **Why pointwise minimal?** Lemma 67.1 returns some G ∈ K near f, so the Liouville estimate must hold for the whole family's infimum. Is there a cylinder analogue of "minimal price", e.g. the cheapest paint?
4. **Role of Part VIII for the cylinder.** Part VIII (projective lines and planes over F_p, digit lifting, spectral resolution) serves the residue-side Inputs 31.1/31.3 and §§48-49 (rotation, Galois sum). It is not part of the tensor route. Its connection to fixed slots of Frobenius on the cross-section may be closer to the cylinder than Parts V-VII are, but I did not read it in detail.
5. **The constant √2 - 1.** It comes from the Euclidean unit square (diagonal √2). Thm 50.4 makes χ = sup gap, but the actual value of χ is not determined. Is it exactly √2 - 1, which would need an upper bound construction? The cylinder's quaternion corners give a natural square. Computing its gap is proposal P2.

### Unreadable or garbled OCR (printed pages)
- p. 313: Lemma 50.1 statement garbled (reconstructed as A ≼_a B, A' ≼_a B' ⇒ A + A' ≼_a B ⊕ B').
- p. 313: (300) in Lemma 50.A garbled.
- p. 315: parts of Lemma 50.2's proof garbled (definition of Z(h)).
- p. 316: the displayed definition preceding Prop. 50.3 is missing.
- p. 317: (303) in Thm 50.4 garbled; the line after "the separation just proved gives" is garbled.
- p. 319-320: (305), (306), (307) partly missing.
- p. 327-328: definition of κ and last line of (315) garbled.
- p. 332-333: the Z construction in the proof of Prop. 53.1 is garbled.
- p. 341: displays of Prop. 55.2 missing.
- p. 404: (391) garbled.
- p. 406: a subsection-like header is OCR noise.
- p. 413: the definition of a_p(T) in (407) is partly garbled.
- p. 418: the hypothesis display (416) of Input 64.1 is missing (shown as "## II").
- p. 585-586: (523), (524), (525), (526) partly garbled.
- p. 589: (529) garbled.
- p. 593: the display after the cut decomposition is garbled.
- p. 594: Lemma 84.1 is in a broken table, but readable.
- p. 690ff: §91.2 parameter tables partly garbled.
- p. 709: the table in the proof of Thm 91.2 is garbled.
- p. 709: **the inequality of Theorem 91.2 itself is missing.** Reconstructed in (a).
- p. 1057: (1104) in Prop. 114.A is garbled; the displayed consequence is readable.
- p. 1058: the "Then at every prime" display of Prop. 114.B is partly merged.
