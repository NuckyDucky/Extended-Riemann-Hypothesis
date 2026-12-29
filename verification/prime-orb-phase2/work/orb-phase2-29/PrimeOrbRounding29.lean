import PrimeOrbGrid29

/-!
# A shorter coefficient grid at the four-site consumer

The first result installs the new rounding in the original Fit statement.
The polygon route uses the stricter constant once the selected width reaches five.
No coding of words is needed there.
-/
noncomputable section
namespace PrimeOrb.Grid
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000
variable {w A D r : ℕ}

theorem fit (hw : 0 < w) (h : ¬ Tests (2*A+3) D w) : RootedPrice.Fit A D w := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := dyadic A w 3 (all_widths hw) (card_quad w) (fun j => CylinderTest.read (t j))
    target (fun j => read_bound_by_budget _ (ht j)) (fun f hf hz => by
      by_contra ne
      exact bad ⟨f,hf,hz,ne⟩)
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,r,t,c,hr,ht,hc,?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  rw [CylinderWire.binary]
  by_cases e : a = d ∧ b = g
  · simpa only [target,CylinderTest.read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_left e] using hz
  · simpa only [target,CylinderTest.read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_right e] using hz


theorem small_scaled {t : Term w} (ht : Binary t) {A P : ℕ} {c : ℤ}
    (hc : |c| ≤ 2 ^ ((2*A+P)*w)) :
    (scale_by_budget t c (-(((A+P)*w : ℕ) : ℤ))).Small (2*A+P) := by
  have h1 : (1:ℤ) ≤ 2 ^ ((2*A+P)*w) := one_le_pow₀ (by norm_num)
  refine ⟨?_, fun x i a => ?_, fun x i a => (ht.2.1 x i a).trans h1,
    fun x i a => (ht.2.2.1 x i a).trans h1, fun x i a => (ht.2.2.2 x i a).trans h1⟩
  · change |-(((A+P)*w : ℕ) : ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right w (show A+P ≤ 2*A+P by omega)
  · change |c * _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ht.1 x i a) (abs_nonneg c)).trans
      (by simpa using hc)

theorem read_actual {t : Term w} (h : Binary t) (x : Quad w) :
    |CylinderTest.read t x| ≤ 2^(2*(t.u+t.v)) := by
  unfold CylinderTest.read Term.contract
  refine sum_four (u := t.u) (v := t.v) _ fun i j a b => ?_
  have small {p q : ℤ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |p*q| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hp hq (abs_nonneg _) (by decide)).trans (by decide)
  exact small (small (small (h.1 _ _ _) (h.2.1 _ _ _)) (h.2.2.1 _ _ _)) (h.2.2.2 _ _ _)

theorem read_small {t : Term w} (h : Binary t) (x : Quad w) :
    |CylinderTest.read t x| ≤ 2^(2*w) :=
  (read_actual h x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (capacity t)))

/-- The width budget has moved from 2A+9 to 2A+7. -/
theorem rule (hw : 5 ≤ w) (h : ¬ Tests (2*A+1) D w) :
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧ (∀ i, (t i).Small (2*A+7)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |(if a = d ∧ b = f then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(t i).e * ↑((t i).contract a b d f))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹ := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := dyadic A w 1 (narrow hw) (card_quad w) (fun j => CylinderTest.read (t j))
    target (fun j => read_small (ht j)) (fun f hf hz => by
      by_contra ne
      exact bad ⟨f,hf,hz,ne⟩)
  let e := -(((A+7)*w : ℕ):ℤ)
  refine ⟨r,fun i => scale_by_budget (t i) (c i) e,hr,
    fun i => small_scaled (A := A) (P := 7) (ht i) (hc i),?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  have hh (i : Fin r) : (scale_by_budget (t i) (c i) e).contract a b d g =
      c i * CylinderTest.read (t i) ((a,b),(d,g)) := by
    simp only [CylinderTest.read,Term.contract,scale_by_budget,mul_sum,mul_assoc]
    rfl
  have he (i : Fin r) : (scale_by_budget (t i) (c i) e).e = -(((A+(6+1))*w : ℕ):ℤ) := rfl
  simp only [hh,he]
  by_cases same : a = d ∧ b = g
  · simpa only [target,ite_eq_left same,Int.cast_one] using hz
  · simpa only [target,ite_eq_right same,Int.cast_zero] using hz

end PrimeOrb.Grid
end
#print axioms PrimeOrb.Grid.fit
#print axioms PrimeOrb.Grid.read_small
#print axioms PrimeOrb.Grid.rule
