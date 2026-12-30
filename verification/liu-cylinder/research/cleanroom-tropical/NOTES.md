# Clean-room notes: tropical comparison and extension theorems

Written 24 December 2026, alongside `CleanTropical.lean` in this folder.

## Status

All four results from `SPEC.md` are proved, in one file: Lemma A, Theorem C, Theorem E and Theorem I. There is no `sorry`, no `axiom` declaration and no `set_option`.

Check command (one file, no `-ProjectLib`, no Lake):

```powershell
& '~\ERH-Local\L37\Check-SharedLean.ps1' -Source '~\ERH-Link\cleanroom-tropical-20261224\CleanTropical.lean' *> scratch\run4.log
```

The final run (`scratch/run4.log`) gave no errors and no warnings. The file imports only Mathlib modules, chosen narrowly so that a check takes seconds instead of minutes: `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Order.Zorn`, `Mathlib.Algebra.Order.Floor.Semiring`, `Mathlib.Algebra.Group.Hom.Defs` and the tactic modules `Common`, `Linarith`, `Positivity` and `Ring`.

## Axiom report

Verbatim output of the `#print axioms` lines at the end of the file (`scratch/run4.log`):

```
'CleanRoom.Tropical.lemmaA' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremE' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremI' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremC_unbundled' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremE_unbundled' depends on axioms: [propext, Classical.choice, Quot.sound]
'CleanRoom.Tropical.theoremI_unbundled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Final statements (namespace `CleanRoom.Tropical`)

Hypothesis packages, transcribed from `SPEC.md`:

- `SupMulDistrib A` is (D): `∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c`.
- `RelAxioms R` is the structure with fields `of_le` (R1), `trans` (R2), `mul_right` (R3), `sup_le` (R4) and `one_le` (R5).
- `IsPowerUnit R u` is `∀ x, ∃ n : ℕ, R x (u ^ n)`.
- `IsPrice S v` (for `[Mul B] [Max B]`) is the structure with fields `mono` (P1), `map_mul` (P2) and `map_sup` (P3).

```lean
theorem lemmaA {x y c : ℝ} (h : ∀ n : ℕ, 0 < n → (n : ℝ) * x ≤ n * y + c) : x ≤ y

theorem theoremC (hD : SupMulDistrib A) {R : A → A → Prop} (hR : RelAxioms R) {u : A}
    (hu : IsPowerUnit R u) {x y : A} (h : ∀ v : A → ℝ, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j)

theorem theoremE (hD : SupMulDistrib A) {R : A → A → Prop} (hR : RelAxioms R) {u : A}
    (hu : IsPowerUnit R u) (L U : A → ℝ → Prop) (hL1 : L 1 0)
    (hLU : ∀ x p, L x p → U x p)
    (hLmul : ∀ x y p q, L x p → L y q → L (x * y) (p + q))
    (hUmul : ∀ x y p q, U x p → U y q → U (x * y) (p + q))
    (hUsup : ∀ x y p q, U x p → U y q → U (x ⊔ y) (max p q))
    (hUu : ∃ c : ℝ, U u c)
    (hcons : ∀ x y p q, L x p → U y q → R x y → p ≤ q) :
    ∃ v : A → ℝ, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p)

theorem theoremI {B : Type*} [CommMonoid B] [SemilatticeSup B] (hD : SupMulDistrib A)
    {R : A → A → Prop} (hR : RelAxioms R) {S : B → B → Prop} {v : B → ℝ}
    (hv : IsPrice S v) (f : B →* A) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hRS : ∀ x y, R (f x) (f y) → S x y) {u' : B} (hu' : IsPowerUnit R (f u')) :
    ∃ w : A → ℝ, IsPrice R w ∧ ∀ x, w (f x) = v x
```

Here `A` has `[CommMonoid A] [SemilatticeSup A]`. The file also contains `theoremC_unbundled`, `theoremE_unbundled` and `theoremI_unbundled`. Each restates its theorem with every hypothesis written out as an explicit `∀` exactly as listed in `SPEC.md`, with no packaging structures, and each is a one-line corollary of the packaged version.

Dependencies: Theorem C and Theorem E are proved independently from the shared machinery of Steps 2–8. Theorem I is a corollary of Theorem E.

## Literature actually consulted

- **T. Fritz, "Abstract Vergleichsstellensätze for preordered semifields and semirings I"**, arXiv:2003.13835 (SIAM J. Appl. Algebra Geom. 7 (2023)). I read it through the arXiv HTML rendering (`ar5iv.labs.arxiv.org`). This is the main source. The results used are Thm 4.2, Cor 4.3, Lemma 5.1, Lemmas 6.3–6.4, Prop 6.5, Thm 6.6, Remark 7.10, Thm 7.15 and Thm 7.17.
- **T. Fritz, "… II"**, arXiv:2112.05949. I read only the abstract. Nothing in the proof depends on it.
- **"A generalization of Strassen's theorem on preordered semirings", Order 39 (2022) 209–228.** `SPEC.md` lists this under T. Fritz, but the Order paper with this title is by **Péter Vrana** (arXiv:2003.14176, whose arXiv title is "A generalization of Strassen's spectral theorem"). I reviewed its abstract and the list of its results. It treats only homomorphisms to the nonnegative reals, and no step here relies on it. Fritz's similarly named "A generalization of Strassen's Positivstellensatz" (arXiv:1810.08667) is not on the list by title, and I did not open it.
- **Strassen (1988), Zuiddam's thesis (2018) and the Wigderson–Zuiddam survey** are not on arXiv, so I did not consult them directly. The overall scheme is the one Fritz, AV I, rederives from Strassen in §8: extend to a maximal preorder, show it is total, then embed into the reals.
- I did not open GitHub, any other formalization, or any file on this machine outside this folder and the Mathlib sources. One `WebFetch` of the arXiv PDF of AV I was cached by the tool under the session's tool-results folder. That path contains `.claude`, so I did not open it, and I used the HTML version instead.

## Step-by-step sources

Each step names the paper and section or theorem it follows, and marks where I had to devise my own argument.

**Step 1. Lemma A (`lemmaA`).** This is the Archimedean property of ℝ, via Mathlib's `exists_nat_gt`. It is elementary and needs no paper. It is also used for additivity in Step 8 and inside Theorem E.

**Step 2. Elementary facts.** The lemmas are `mul_sup_of`, `mul_le_mul_of`, `RelAxioms.refl`, `mul_both`, `pow_both`, `sup_both`, `le_mul` and `pow_le_pow`. Together they say that R is a preorder compatible with products and joins. So (A, ⊔, ·) with R is a preordered semiring in the sense of Fritz AV I §3, with ⊔ as addition, and "1 ≥ 0" holds once a zero is adjoined. These are routine.

**Step 3. Asymptotic cancellation (`RelAxioms.pow_cancel`, `RelAxioms.asymp_cancel`).** If s·z ≲ t·z, then s^k ≲ t^k·u^M for every k, where M is fixed by z ≲ u^M. This follows the mechanism in the proof of Fritz AV I Thm 7.15, which removes the factor a from a·x ≤ a·y by using a ≤ u^k and 1 ≤ a·u^k. Here 1 ≲ z is (R5).

`RelAxioms.all_le_of_degenerate` is my own short lemma: if u^n ≲ u^k with k < n, then everything is ≲ u^k.

**Step 4. Join-polynomial identity (`Tri`, `constStep`, `mulStep`, `supStep`, `Tri.psi`, `Tri.phi`, `Tri.phi'`).** This adapts Fritz AV I Lemma 5.1, "a peculiar polynomial identity". That lemma says Σ_i (A_i Σ_j B_j Y^j + B_i Σ_j A_j X^j)·h_i(X,Y) is symmetric in X and Y, where h_i = Σ_{k=1}^{i} X^{i−k}Y^{k−1}.

The adaptation is my own. With idempotent addition, h_{i+1}(a,b) = (a ⊔ b)^i, and the identity becomes P(c)·Q(b) ⊔ Q(c)·P(a) = P(c)·Q(c), with c = a ⊔ b. A has no zero, so there are no explicit coefficient lists. Instead, the inductive predicate `Tri a b p q r` records (P(a), P(b), P(a ⊔ b)) for join-polynomials P built from constants and the variable by products and joins. The identity is then proved by structural induction.

**Step 5. One-step extension (`Ext`, `Ext.of_rel`, `Ext.new`, `Ext.relAxioms`).** This follows Fritz AV I Lemma 6.3(a). In a semifield, adjoining x ≤ y gives a ⪯ b exactly when a ≤ Σ r_i x^i and Σ r_i y^i ≤ b for some coefficients r_i.

The deviation is my own. A is not a semifield, so transitivity cannot divide by the middle term as Fritz does. Instead, `Ext R a b s t` allows a multiplier w: s·w ≲ P(a) and P(b) ≲ t·w. Transitivity then uses the multiplier w·t·w′ together with the product polynomial. The proof never needs `Ext` to be the smallest such relation. It only needs `Ext` to satisfy (R1)–(R5) and to contain both R and the new pair (a, b).

**Step 6. Dichotomy (`Ext.dichotomy`).** This follows Fritz AV I Lemma 6.4: if adjoining x ≤ y and adjoining y ≤ x both yield a ⪯ b, then a ≤ b. Fritz multiplies by T = Σ_i (r_i + s_i) h_i(x,y), applies Lemma 5.1, and cancels T.

Here T becomes P(c) ⊔ Q(c), after both polynomials are rescaled to a common multiplier W. Without division, the conclusion is s·z ≲ t·z with z = W·(P(c) ⊔ Q(c)). Step 3 then turns this into asymptotic information.

**Step 7. Zorn's lemma and totality (`exists_total_ext`).** This follows Fritz AV I Thm 6.6, which uses Zorn's lemma to reach a maximal preorder still avoiding x ≤ y, and Prop 6.5, which shows that such a maximal preorder is total by way of Lemma 6.4. It is the same scheme as Strassen's proof through maximal preorders. In Lean it is Mathlib's `zorn_le_nonempty₀` applied to relations ordered pointwise.

The deviation is my own. Step 6 gives only s·z ≲ t·z, so a maximal relation that avoids a single pair is not enough. The relation must instead avoid a whole set `Bad` of pairs with two properties:
- `hcomb`: any two bad pairs can be combined into one bad pair that both extensions reach.
- `hasymp`: the set is stable under s ↦ s^k and t ↦ t^k·u^M.

Theorems C and E each supply their own `Bad`.

**Step 8. Rate functional (`rate`, `bracket`, `rate_bracket`, `rate_mono`, `rate_mul`, `rate_sup`, `rate_unit`, `isPrice_rate`, `rel_of_rate_lt`).** This follows Fritz AV I Thm 4.2: a multiplicatively Archimedean, totally preordered semifield order-embeds into ℝ₊, ℝ₊^op, 𝕋ℝ₊ or 𝕋ℝ₊^op. In the tropical case 1 ≈ 2, so x + y ≈ max(x, y), and Hölder's theorem gives the embedding. It also follows Cor 4.3 for the normalization φ(u) > 1.

The construction is my own, because A has no inverses. Hölder's embedding is replaced by the explicit functional rate(a) = inf{k/n : a^n ≲ u^k}. Non-degeneracy of u, meaning u^n ≲ u^k implies n ≤ k, takes the place of the semifield hypothesis. Additivity comes from brackets u^k ≲ a^n ≲ u^{k+1} together with Lemma A. Preservation of max comes from totality.

**Step 9. Theorem C (`theoremC`).** This is Fritz AV I Thm 7.15, implication (a)⇒(b), "x^n ≤ u^{⌊εn⌋} y^n for n ≫ 1". Here it is specialized to idempotent addition, where there are no monotone homomorphisms to ℝ₊ and only tropical ones remain. The SPEC form uses ε = 1/m and n = m·j.

The proof goes by contrapositive, with Bad = {(x^N, y^N·u^K) : m·K < N}. Bad pairs combine through common exponents and a max of the u-exponents. They are stable under powers because N ≥ mK + 1. In the maximal relation, u is non-degenerate: otherwise x^{mk+1} ≲ u^k ≲ y^{mk+1}·u^k, which is a bad pair. Totality then gives y^{m+1}·u ≲ x^{m+1}, so rate(x) ≥ rate(y) + 1/(m+1).

**Step 10. Theorem E (`theoremE`, with `real_ratio`).** This resembles Fritz AV I Thm 7.17, which extends monotone homomorphisms from a subsemiring that contains u. The proof here is different and is my own. Fritz uses compactness of the test spectrum (Prop 7.9) and a Stone–Weierstrass separation (Lemma 7.14). Here Step 7 is rerun with Bad = {(s, t) : L s p, U t q, q < p}:
- Two bad pairs combine to (s₁s₂, t₁s₂ ⊔ s₁t₂).
- Stability under powers uses U u c and the Archimedean property.

The maximal relation is total. If every L-value is 0, the zero price works. Otherwise there is some L x₀ p₀ with p₀ > 0. In that case u is non-degenerate, since a degenerate u would force p₀ ≤ 0 through Lemma A, and the price is λ·rate with λ = p₀/rate(x₀).

`real_ratio` is my own Archimedean lemma on ℝ. It converts the consistency of the maximal relation into p·rate(y) ≤ q·rate(x) whenever L x p and U y q. That gives equality on L and the upper bounds on U.

**Step 11. Theorem I (`theoremI`).** This is Theorem E applied with L = U = {(f x, v x)}; compare Fritz AV I Remark 7.10 (functoriality) and Thm 7.17. Closure of L under products and joins comes from f being a monoid hom that preserves joins, together with (P2) and (P3) for v. Consistency comes from R(f x, f y) → S x y and (P1) for v. The power unit is f u′, with c = v u′.

## Unfinished

Nothing in the requested scope is unfinished. Two scope notes:
- Theorem C uses no hypotheses beyond those in `SPEC.md`. It holds for m = 0 as well, and the same contrapositive argument covers that case.
- (D) is not assumed on B in Theorem I, because the proof does not need it.

## Scratch files

`scratch/` holds an API-lookup test (`Test0.lean`, `Test0.log`) and the logs of the four checks of `CleanTropical.lean`:
- `run1.log`: two `dsimp` errors, since fixed.
- `run2.log`: clean.
- `run3.log`: clean, after adding the unbundled wrappers.
- `run4.log`: clean, the final run, after correcting the header's literature line and removing an unused import.
