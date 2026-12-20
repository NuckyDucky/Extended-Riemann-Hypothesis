import LiuSlice

/-!
Six translates of the compact positive window have constant sum.
The adjacent difference has zero sum and constant first moment on
each folded ray. These are algebraic statements about the actual F.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Finset

def plateau (q : ℝ) : ℝ := 4 * (1-q⁻¹)^2 * (q-1) * (q^2-1) * (q^3-1)
def residual (q : ℝ) (f : ℝ → ℝ) :=
  three q (q^3) (q^2) q (step q q⁻¹ (step q q⁻¹ f))

theorem plateau_pos {q : ℝ} (hq : 1 < q) : 0 < plateau q := by
  have ha := sub_pos.mpr hq
  have hb := sub_pos.mpr (one_lt_pow₀ hq (show (2:ℕ) ≠ 0 by decide))
  have hc := sub_pos.mpr (one_lt_pow₀ hq (show (3:ℕ) ≠ 0 by decide))
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  unfold plateau
  positivity

theorem as_difference (q x : ℝ) :
    window q x = residual q F x - residual q F (q*x) := by
  unfold window op
  rw [show three q 1 q⁻¹ q⁻¹ F = step q 1 (step q q⁻¹ (step q q⁻¹ F)) from rfl,← slide]
  change -(residual q F (q*x) - 1 * residual q F x) = _
  ring

theorem residual_zero {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (hb : q^5*x ≤ 1) :
    residual q F x = 0 := by
  unfold residual
  rw [← slide,← slide]
  have h (n : ℕ) (hn : n ≤ 2) : three q (q^3) (q^2) q F (q^n*x) = 0 := by
    refine (three_congr (g := low) ?_).trans (vanish_low ..)
    intro m hm
    have hr : q^m*(q^n*x) ≤ 1 := by
      rw [← mul_assoc, ← pow_add]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega : m+n ≤ 5)) hx.le).trans hb
    exact ite_eq_left hr
  have h0 : three q (q^3) (q^2) q F x = 0 := by simpa using h 0 (by decide)
  have h1 : three q (q^3) (q^2) q F (q*x) = 0 := by simpa using h 1 (by decide)
  have h2 : three q (q^3) (q^2) q F (q*(q*x)) = 0 := by
    rw [show q*(q*x) = q^2*x by ring]
    exact h 2 (by decide)
  change (three q (q^3) (q^2) q F (q*(q*x)) - q⁻¹ * three q (q^3) (q^2) q F (q*x)) -
    q⁻¹ * (three q (q^3) (q^2) q F (q*x) - q⁻¹ * three q (q^3) (q^2) q F x) = 0
  rw [h0,h1,h2]
  ring

theorem residual_const {q x : ℝ} (hq : 1 ≤ q) (hx : 1 ≤ x) :
    residual q F x = -plateau q := by
  have he (y : ℝ) (hy : 1 ≤ y) : F y = high y := by
    unfold F
    split
    · rename_i h
      rw [le_antisymm h hy]
      norm_num [low, high]
    · rfl
  unfold residual
  have he' (y : ℝ) (hy : 1 ≤ y) :
      step q q⁻¹ (step q q⁻¹ F) y = 4*(1-q⁻¹)^2 := by
    rw [← high_second (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hy)]
    have h1 := one_le_mul_of_one_le_of_one_le hq hy
    have h2 := one_le_mul_of_one_le_of_one_le hq h1
    simp only [step,he _ hy,he _ h1,he _ h2]
  refine (three_congr (g := fun _ => 4*(1-q⁻¹)^2) ?_).trans ?_
  · intro n _
    exact he' _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hx)
  · unfold three step plateau
    ring

theorem telescope {q : ℝ} (hq : 0 < q) (x : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), (g (q*(x/q^j)) - g (x/q^j)) = g (q*x) - g (x/q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,show q*(x/q^(n+1)) = x/q^n by rw [pow_succ]; field_simp]
    ring

theorem folded_mass {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (ha : x ≤ 1) (hb : 1 ≤ q*x) :
    ∑ j ∈ range 6, window q (x/q^j) = plateau q := by
  have hp := zero_lt_one.trans_le hq
  have h0 := residual_zero hq (show 0 < x/q^5 by positivity)
    (by rw [mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]; exact ha)
  have h := telescope hp x (residual q F) 5
  rw [residual_const hq hb,h0,sub_zero] at h
  rw [← neg_inj,← h,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [as_difference,neg_sub]

theorem folded_zero {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (ha : x ≤ 1) (hb : 1 ≤ q*x) :
    ∑ j ∈ range 7, signed q (x/q^j) = 0 := by
  have hp := zero_lt_one.trans_le hq
  have h0 := left_cut hq (show 0 < x/q^6 by positivity)
    (by rw [mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]; exact ha)
  unfold signed
  exact (telescope hp x (window q) 6).trans (by rw [right_cut hq hb,h0,sub_zero])

theorem folded_difference {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (ha : x ≤ 1)
    (hb : 1 ≤ q*x) (f : ℕ → ℝ) :
    ∑ j ∈ range 7, f j * signed q (x/q^j) =
    ∑ j ∈ range 6, (f (j+1) - f j) * window q (x/q^j) := by
  have hp := zero_lt_one.trans_le hq
  have h0 := left_cut hq (show 0 < x/q^6 by positivity)
    (by rw [mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]; exact ha)
  simp only [signed,mul_sub,sub_mul,sum_sub_distrib]
  rw [show (7:ℕ) = 6+1 by decide, sum_range_succ',sum_range_succ (fun j => f j * window q (x/q^j))]
  simp only [pow_zero,div_one,right_cut hq hb,h0,mul_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show q*(x/q^(j+1)) = x/q^j by rw [pow_succ]; field_simp]

theorem folded_affine {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (ha : x ≤ 1)
    (hb : 1 ≤ q*x) (a b : ℝ) :
    ∑ j ∈ range 7, (a + b*j) * signed q (x/q^j) = b * plateau q := by
  rw [folded_difference hq hx ha hb (fun j => a + b*j),← folded_mass hq hx ha hb,mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

#print axioms plateau_pos
#print axioms as_difference
#print axioms folded_mass
#print axioms folded_zero
#print axioms folded_difference
#print axioms folded_affine
end Scott.Endpoint.Slice
