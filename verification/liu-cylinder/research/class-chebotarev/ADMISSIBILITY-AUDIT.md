# Admissibility audit: the S₄ class-address metric against Liu's §32, condition by condition

*2026-12-23. Requested by Nick: extract Liu's exact admissibility conditions, test each separately against the S₄ metric, check what our existing infrastructure supplies, keep existence apart from extension, and isolate the smallest missing statement. No tensor geometry, spectral height inequality or ERH is used as a proof input. Lean files use only standard axioms.*

**Sources read for this audit.**
- Liu 2612.04369 §32.1–32.4 (OCR pages 196–199 in the scratchpad).
- Local copies of `verification/liu-cylinder/{Geometry,Supplements,TensorRoute}.md` and `research/hankel/{NilpotentCutoff,CommonCutoff}.md`, `RecoveryJet.lean` (ERH-Local/tmp/xi-git).

**Not re-verified here.**
- Liu's Theorems 50.4 and 91.2 (we rely on our earlier notes).
- The full Lean dependency chains of the hankel files.

## 1. Liu's definitions, verbatim in substance (§32.2)

**Tensors.** A tensor on a finite set V is a rational array on ∏_{v∈V} Y_v.
- **Restriction.** S ≼ T means S(x) = Σ_y T(y) ∏_v A_v(x_v, y_v) for rational matrices A_v.
- **Products and sums.** S ⊗ T pairs the indices at each vertex. S ⊕ T uses a common sector choice at every vertex and is zero on mixed sectors.
- **Diagonals.** D_U(q) is 1 when all indices on U agree, with alphabet size q, and singleton indices elsewhere.

**Approximate order.** For nonzero integral tensors, S ≼_a T means:
- **∀** η > 0, **∀** C′ ≥ 1, **∀** m ≥ m₀(η, C′), **∀** θ ∈ ℝ,
- **∃** at most exp(ηm) signed contractions of T^{⊗m} (matrices with entries 0, ±1), each divided by 2^{h_ν} with integers h_ν ≥ 0,
- whose sum approximates θ·S^{⊗m} **modulo ℤ**, entrywise within exp(−C′m).
- There is no growth condition on m₀.

**Admissible valuation.** A real function F(T; y), with y: V → P a placement of legs at positions, satisfying:

| | Condition |
|---|---|
| A1 | F = 0 on the zero tensor, and when the positions coincide |
| A2 | monotone for ≼ on nonzero tensors |
| A3 | additive under ⊗ |
| A4 | monotone under ≼_a on integral tensors |
| A5 | grouping legs along V → V′ gives the same value with the induced positions, whenever the positions come from V′ |
| A6 | F(S + T) ≤ max(F(S), F(T)) + F(D_V(2)) for S, T, S + T nonzero |

**Pair distance.** d(u, v) = F(D_{1,2}(2); u, v)/log 2. Lemma 32.A: d is a pseudometric, and F(D_{1,2}(q)) = d·log q.

**Liu's chain (§32.3).**
- **Input 32.2 (separation).** If F(S) ≤ F(T) for every admissible F on V, then S ≼_a T.
- **Lemma 32.3.** Approximations of θS^{⊗m} by J contractions give approximations of θX_n by J·2^m·2^{2r} four-cycle summands.
- **Prop. 32.4.** Inputs 32.1 and 32.2 give an admissible F on four positions with a strict gap.
- **Prop. 32.5** then needs an isometric extension with segments on which every distance function is convex. That is the §51 extension.

## 2. Two different questions

- **E (existence).** Some admissible F on four positions has a strict gap. This is what Prop. 32.4 produces and what Prop. 32.5 onward consumes.
- **X (extension).** Our particular metric, d(g, h) = √(|C(g)| + |C(h)|) on four S₄ classes up to scale, is the pair distance of some admissible F.

X implies E, but not conversely. Liu's downstream argument needs only E; X is a strictly stronger, more specific demand. Scale is harmless: A1–A6 are preserved by multiplying F by λ > 0.

## 3. The field-free statement (M)

With S_L = T₀₂,₁₃(2^L) and T_L = T₀₁,₂₃(2^L) ⊕ T₀₃,₁₂(2^L):

> **(M)** ∃ L ≥ 1 such that S_L ⋠_a T_L. Spelled out: ∃ L, ∃ η > 0, ∃ C′ ≥ 1 such that for arbitrarily large m ∃ θ ∈ ℝ with the following property: no family of at most exp(ηm) signed dyadic contractions of T_L^{⊗m} approximates θ·S_L^{⊗m} modulo ℤ within exp(−C′m) entrywise.

- **E ⇒ (M)** (`lean/AdmissibleSkeleton.lean`, `strict_gap_gives_M`; standard axioms).
  - The tensor facts enter as named hypotheses: F(S_L) = L(d₀₂ + d₁₃) log 2 from A3 and Lemma 32.A; F(T_L) ≤ L·max(pairings)·log 2 + F(D_V(2)) from A2 and A6; F(D_V(2)) ≤ (spanning-tree length)·log 2 from the Lemma 32.A contraction argument; and A4.
  - **Conclusion:** S_L ⋠_a T_L for every L > MST/gap.
- **Input 32.1 ⇒ (M)**: Lemma 32.3, read contrapositively.
- **(M) + Input 32.2 ⇒ E**: the argument of Prop. 32.4. If F(S_L) ≤ F(T_L) held for every admissible F, separation would give S_L ≼_a T_L. *Not formalized.*

**(M) mentions no field and no group.** The S₄ class geometry cannot supply (M). Whether *some* strict-gap valuation exists is a statement about the crossing tensor over ℚ. Arithmetic can at most choose *which* valuation (question X).

**Quantitative difference between candidates** (`numerics/admissibility_block.py`): the block length at which a given metric forces (M) is L > MST/gap.

| Metric | gap | MST | L needed |
|---|---|---|---|
| Unit square (Liu's plane) | 0.828 | 3.000 | > 3.6 |
| S₄ class addresses (exact, 3-dim) | 0.087 | 10.49 | > 120.1 |

So if the exact S₄ metric were admissible, it would force (M) only at block length about 120, against 3.6 for the square. **A strict-gap valuation with S₄ distances would be a much weaker witness of (M) than the plane.**

## 4. Each admissibility condition against the S₄ metric (question X)

The metric fixes F only on the pair diagonals D_uv(q). Here is what each condition demands beyond that, and what is known.

| Condition | What it demands of an extension | Status for the S₄ metric |
|---|---|---|
| A1 | d(u, u) = 0 | holds (Euclidean) |
| A2 (≼) | monotone under all rational restrictions | consistent on the sub-family generated by pair diagonals. For a full extension, A2 + A3 force a value on every tensor at least the "rank-type" lower bounds; no obstruction found, none proved absent |
| A3 (⊗) | additivity | fixes F on products of pair diagonals: F(T_{ab,cd}(q)) = (d_ab + d_cd) log q. Consistent |
| **A4 (≼_a)** | F(S) ≤ F(T) whenever S ≼_a T, **for all pairs of integral tensors** | **the binding condition.** On the crossing pair it requires (M) at L > 120 (section 3). On all other pairs it requires compatibility with every mod-ℤ approximate relation, none of which our tools compute |
| A5 (grouping) | invariance when legs share a position | holds on the four distinct positions; constrains only the extension to coincident placements |
| A6 (addition) | F(S + T) ≤ max + F(D_V(2)) | consistent on the crossing pair at every L once F(D_V(2)) ≤ MST·log 2; the S₄ MST is 10.49 |
| Lemma 32.A | pseudometric | holds |
| §51–53 (for Prop. 32.5 onward) | isometric geodesic extension with convex distance functions; for the minimal valuation, the parallelogram law | the metric is Euclidean (Gram eigenvalues 4, 9, 28), so its convex hull in ℝ³ is a geodesic extension with convex distance functions. Liu's plane arises for the *minimal* valuation; the S₄ metric needs 3 dimensions (squared volume 28), so it is not minimal in that sense, and this is no contradiction |

**The smallest missing statement for X is A4.** All of A4 is required, not only its instance at the crossing pair. Every other condition is either satisfied by the metric or only constrains how F is filled in on other tensors.

## 5. The five requirements in Geometry.md §3, against the S₄ construction

Geometry.md (our own, pre-dating this session) says that turning the square's geometric difference 2(√2 − 1)w into an admissible evaluation must "charge the direct-sum tag, handle coefficients, the allowed error and the modular correction, and justify the existence of an evaluation with those prices".

| Requirement | Where it sits in Liu's §32 | For S₄ |
|---|---|---|
| Direct-sum tag | the factor 2^m from opening the ⊕ sectors in Lemma 32.3, made negligible by large block length L | handled by the same mechanism, but needs L > 120 instead of > 3.6. Not an obstruction, a 33× worse rate |
| Coefficients | signed {0, ±1} contractions with dyadic divisions 2^{h_ν} (inside ≼_a) | metric-independent; part of A4 |
| Allowed error | exp(−C′m) entrywise (inside ≼_a) | metric-independent; part of A4 |
| Modular correction | approximation modulo ℤ (inside ≼_a) | metric-independent; part of A4. Geometry.md §4 already notes that real-norm arguments fail here |
| Existence of an evaluation | E, or X for our metric | E is equivalent to (M) given Input 32.2; X additionally needs all of A4 |

So four of the five requirements are components of the single condition A4. The fifth (the tag) is handled generically, at a cost set by MST/gap.

## 6. What our existing infrastructure supplies

| Tool | What it controls | Relation to the missing condition A4 / (M) |
|---|---|---|
| NilpotentCutoff (`gaps`, `lower_gap`, `pass_iff_paint`, `field_iff_paint`, `fixed_paint_failure`) and NilpotentJoin | real quadratic readings; the mixed coefficient L; the worse-sign cost D − \|L\|; the turn lowers it (`worse_cost_eq_iff`) | supplies an **exact two-orientation version of the A6 shape**: H(u + v) = D + L ≤ 2(H(u) + H(v)), i.e. a sum bounded by the max plus a fixed charge. It works in **real** norms, while A4 is **modulo ℤ**. Geometry.md §4: an approximation allowing an arbitrary multiple of a large integer per entry can have an enormous real difference. So the nilpotent identities cannot certify A4 without a bridge from real to modular error |
| CommonCutoff (`field_iff_pass`, `common_failure`, the integer box) | one fixed integer polynomial witnesses a field failure at every late cutoff | its integer box is a modular-friendly object: integer coefficients \|z_i\| ≤ n. This is the closest existing structure to ≼_a's dyadic integer contractions, but it tests a quadratic form's sign, not a contraction count |
| RecoveryJet (`read`, `band_iff`, `quadrature`, `closest`, `sites_iff_paint`) | the mixed coefficient detects recovery points in the plane | real-plane geometry; same real-versus-modular limitation |
| Supplements: fixed-pairing measurement (‖K_Y‖_tr − tr K_Y)/\|P\| = 60 versus 0 | bare translation matrices K_Y = [Y(g⁻¹h)] lose information that a fixed pairing sees | **directly relevant to X.** The class-address metric is built from character-table data, the same invariant data as K_Y. The Supplements example shows two constructions with equal invariant data differing in a fixed-pairing measurement. If A4 ever forces F to separate such a pair, no F that depends only on class-address data can satisfy it. This is a concrete mechanism by which X could fail where E holds. It is not a proof that X fails |

**The common limitation.** Every existing tool measures in real norms. A4 and (M) are statements modulo ℤ. The missing bridge is a lemma that converts a real-norm lower bound from these tools into a lower bound on the number of dyadic signed contractions approximating θ·S^{⊗m} *modulo ℤ*. TensorRoute.md shows that the repository's current proof of the analogous obstruction (`matrix_obstruction`) obtains it from OpenAI's Diagonal modules, which is tensor geometry.

## 7. Conclusion of the audit

1. The **smallest genuinely missing statement** is (M): ∃ L, S_L ⋠_a T_L. It is field-free. With Liu's separation (Input 32.2), it gives a strict-gap admissible valuation (E). Every strict-gap valuation forces it (Lean).
2. For our particular S₄ metric (X), the missing condition is **A4 in full**: monotonicity under ≼_a for all integral tensors. The crossing instance of A4 is (M) at block length L > 120.
3. Four of Geometry.md's five requirements (coefficients, error, modular correction, evaluation) are components of A4. The direct-sum tag is handled generically, at a rate 33 times worse than the square's.
4. Our nilpotent, common-cutoff and recovery machinery controls real quadratic readings and reproduces the *shape* of A6. None of it reaches the modulo-ℤ condition A4. The specific missing bridge is **a real-to-modular transfer lemma for dyadic signed contractions**.
5. The Supplements fixed-pairing example gives a concrete way X could fail even if E holds: information visible to a fixed pairing but invisible to character-table data. It is worth testing directly against A4.
6. Our earlier statement "X is equivalent to Input 32.1 by Theorem 50.4" conflated X with E and is withdrawn (SYNTHESIS.md corrected). Liu's planar valuation *is* a non-star admissible valuation. The exclusion `class_address_not_star` is only from the quantum-functional family.

## 8. Follow-up (same day): see BRIDGE-M.md

- The shared-matrix correlation is illusory, because the direct sum tags the sector in every leg index.
- Denominator control is free (`DyadicOrder.truncate`). Exact congruence is not (`resolution_lt_tolerance`).
- The constants of **Obstruction (A, D) ⇒ (M) at L = 4D** are checked in Lean (`ParameterMatch`). The sector expansion and the format match are cited from the source.
- θ = ½ is a stronger target than θ = 2^{−Aw} (`half_from_small`).
- The nilpotent jet over the dyadics is a dyadic sum of signed 2-leg contractions (`jet_digits`). It lands on the resource side T.
- Correction to §6 above: the dismissal of NilpotentCutoff was premature. Its coefficient-level structure maps into the contraction algebra (on the resource side). What it lacks is an invariant that separates S from T.
