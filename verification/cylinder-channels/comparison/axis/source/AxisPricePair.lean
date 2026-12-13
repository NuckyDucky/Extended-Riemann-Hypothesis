/-
Uses the transaction laws and binary product estimate from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
See Schanuel/TensorHeight/{Expansion,Defect}.lean for the binary budget
and the definition of a price defect.
-/
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect

/-!
# One integral tensor and one candidate approximation

Only two nontrivial tests are used for *all* the embeddings. Bundling
two shared bits with the test tensor pays for subtracting the candidate
and summing a binary expansion. The zero test enforces nonnegative error.
The shifts are fixed integers, with no choice of a separate local
approximation at each place.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.TensorHeight
open scoped Classical

noncomputable section

variable {K S X : Type} [Field K] [Finite S] [Fintype X]

/-- Two shared bits at the sites pay for subtraction and binary summation. -/
def tag (x : Obj K S) : Obj K S :=
  x * (Raw.label K id (Fin 2)).obj ^ 2

theorem tag_cost (p : Price K S) {x : Obj K S} (hx : x ≠ 0) :
    p (tag x) = p x + 2 * p.width id := by
  rw [tag, p.mul hx (pow_ne_zero 2 (Raw.label_ne K (id : S → S) (Fin 2))), p.pow, Nat.cast_ofNat]
  rfl

variable [Laws] {L : Layout S X} {v z : X → K}

private theorem subtract (q : Price K S) :
    q (Raw.of L (v - z)).obj ≤
      max (q (Raw.of L v).obj) (q (Raw.of L z).obj) + q.width id := by
  have rel : Obj.Res (Raw.of L z).obj (Raw.of L (-z)).obj := by
    apply Obj.res_obj.mpr
    rw [show -z = (fun i => z i * (-1)) from funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  rw [sub_eq_add_neg]
  exact (q.add_le L _ _ id (by simp)).trans
    (add_le_add_left (max_le_max le_rfl (q.res rel)) _)

/-- Pair estimates at any one extension price. -/
private theorem transfer (p q : Price K S) {a e r : ℝ} {M B : ℕ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hv : (Raw.of L v).obj ≠ 0)
    (hm : 20 + 2 * p.width id ≤ r * M)
    (hz : AtMost p (Raw.of L z).obj (p (Raw.of L v).obj - 20 - 2 * p.width id - r * B))
    (tv : q (tag (Raw.of L v).obj) ≤ a * p (tag (Raw.of L v).obj) + e)
    (tz : q (tag (Raw.of L z).obj) ≤ a * p (tag (Raw.of L z).obj) + e) :
    let A := a * (p (Raw.of L v).obj - 20) + 2 * e - q.width id
    q (Raw.of L v).obj ≤ A + a * r * M ∧
    q (Raw.of L (v-z)).obj ≤ A + a * r * M ∧
    AtMost q (Raw.of L z).obj (A - a * r * B) := by
  dsimp only
  rw [tag_cost q hv, tag_cost p hv] at tv
  have w := q.width_nonneg id
  have hi := mul_le_mul_of_nonneg_left hm ha
  have cheap : AtMost q (Raw.of L z).obj
      (a * (p (Raw.of L v).obj - 20) + 2 * e - q.width id - a * r * B) := by
    intro hn
    rw [tag_cost q hn, tag_cost p hn] at tz
    linarith only [tz, mul_le_mul_of_nonneg_left (hz hn) ha, he, w]
  refine ⟨by linarith only [tv, hi, he, w], ?_, cheap⟩
  apply (subtract q).trans
  rw [← le_sub_iff_add_le, max_le_iff]
  refine ⟨by linarith only [tv, hi, he], ?_⟩
  by_cases hn : (Raw.of L z).obj = 0
  · rw [hn, q.zero]
    linarith only [tv, hi, he, q.nonneg (Raw.of L v).obj]
  rw [tag_cost q hn, tag_cost p hn] at tz
  have low : p (Raw.of L z).obj ≤ p (Raw.of L v).obj := by
    linarith only [hz hn, p.width_nonneg id, mul_nonneg hr (Nat.cast_nonneg B)]
  linarith only [tz, hi, he, mul_le_mul_of_nonneg_left low ha]

variable [NumberField K]

private def level (K : Type) [Field K] (M : ℕ) (t : LocalIndex K) : ℝ :=
  t.elim ((M : ℝ) + 1) (fun _ => -(M : ℝ) - 3)

omit [Laws] in
private theorem tax_level (M : ℕ) : tax (level K M) ≤ -1 := by
  rw [tax, div_le_iff₀ (by positivity)]
  simp only [level, Option.elim, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A concrete violation would give a negative bond with only two
nontrivial tests, independently of the field degree. -/
theorem pair_defect (p : Price K S) {M B : ℕ} {r : ℝ}
    (hv : (Raw.of L v).obj ≠ 0) (hi : IntegralEntries v)
    (hr : 0 ≤ r) (hm : 20 + 2 * p.width id ≤ r * M)
    (he : ∀ σ : K →+* ℂ, LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4))
    (hb : ∀ σ : K →+* ℂ, LocalBound (some σ) z ((B:ℝ) - M - 4))
    (hz : AtMost p (Raw.of L z).obj (p (Raw.of L v).obj - 20 - 2 * p.width id - r * B)) :
    ∃ sale : PriceDefect p, sale.tile = (Raw.of L v).obj ∧
      sale.tests = {0, tag (Raw.of L v).obj, tag (Raw.of L z).obj} := by
  refine ⟨⟨_, hv, {0, tag (Raw.of L v).obj, tag (Raw.of L z).obj}, r, hr, ?_⟩, rfl, rfl⟩
  intro T I f P a e nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  let pay (i : I) := a i * (p (Raw.of L v).obj - 20) + 2 * e i - (P.price i).width f
  have costs (i : I) :
      (P.price i) (Raw.of (L.map f) v).obj ≤ pay i + P.slope i * M ∧
      (P.price i) (Raw.of (L.map f) (v-z)).obj ≤ pay i + P.slope i * M ∧
      AtMost (P.price i) (Raw.of (L.map f) z).obj (pay i - P.slope i * B) := by
    have ee : 0 ≤ e i := by simpa using low i 0 (by simp)
    have k := transfer (L := L) (z := z) p ((P.price i).pull f) (nn i) ee hr hv hm hz
      (low i _ (by simp)) (low i _ (by simp))
    dsimp only at k
    rw [Price.width_pull, Function.comp_id] at k
    rw [sl]
    refine ⟨k.1, k.2.1, fun h => k.2.2 ?_⟩
    change Obj.map f (Raw.of L z).obj ≠ 0 at h
    simpa using h
  refine PowerBound.binary hi supp (tax_level M) ?_
  rintro (_ | σ)
  · refine ⟨(fun i => if i then 0 else v), (fun _ => -(M:ℤ)), by simp, ?_⟩
    intro i
    cases i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast, mul_neg, sub_neg_eq_add]
      refine ⟨fun x => (DyadicBound.of_int (hi x)).mono ?_, fun k _ => (costs k).1⟩
      simp only [level, Option.elim]
      linarith only
    | true =>
      simp only [↓reduceIte]
      exact ⟨LocalBound.zero, fun _ hn => (hn (Raw.obj_zero.mpr rfl)).elim⟩
  · refine ⟨(fun i => if i then z else v-z), (fun i => if i then (B:ℤ) else -(M:ℤ)),
      by simp, ?_⟩
    intro i
    cases i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast, mul_neg, sub_neg_eq_add]
      refine ⟨(he σ).mono ?_, fun k _ => (costs k).2.1⟩
      simp only [level, Option.elim]
      linarith only
    | true =>
      simp only [↓reduceIte, Int.cast_natCast]
      refine ⟨(hb σ).mono ?_, fun k => (costs k).2.2⟩
      simp only [level, Option.elim]
      linarith only

end
end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.tag
#print axioms FieldTarget.AxisPrice.tag_cost
#print axioms FieldTarget.AxisPrice.pair_defect
