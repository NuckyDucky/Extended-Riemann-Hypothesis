import LiuSliceRamp
import LiuSlicePhase

/-!
Nonnegativity of the six weights in the folded formula. Their sum
is positive and independent of phase. Each signed reading is between
the smallest and largest adjacent changes, after normalization.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Finset

theorem ramp_high {x : ℝ} (hx : 1 ≤ x) : ramp x = 24-24/x := by
  unfold ramp
  split
  · rename_i hl
    rw [le_antisymm hl hx]
    norm_num
  · rfl

theorem ramp_nonnegative : Pos ramp := by
  intro x hx
  unfold ramp
  split
  · exact le_rfl
  · rename_i hn
    exact sub_nonneg.mpr (div_le_self (by norm_num) (le_of_not_ge hn))

theorem ramp_flat {q x : ℝ} (hq : 1 ≤ q) (hx : 1 ≤ x) :
    step q q⁻¹ ramp x = 24*(1-q⁻¹) := by
  have hp := zero_lt_one.trans_le hq
  have hp' := zero_lt_one.trans_le hx
  unfold step
  rw [ramp_high (one_le_mul_of_one_le_of_one_le hq hx), ramp_high hx]
  field_simp
  ring

theorem two_steps {q : ℝ} (hq : 1 ≤ q) :
    Pos (step q 1 (step q q⁻¹ ramp)) := by
  intro x hx
  have hp := zero_lt_one.trans_le hq
  change 0 ≤ step q q⁻¹ ramp (q*x) - 1 * step q q⁻¹ ramp x
  rw [one_mul]
  apply sub_nonneg.mpr
  rcases le_total 1 x with h|h
  · rw [ramp_flat hq h,ramp_flat hq (one_le_mul_of_one_le_of_one_le hq h)]
  have h0 : ramp x = 0 := ite_eq_left h
  rcases le_total 1 (q*x) with hb|hb
  · rw [ramp_flat hq hb]
    unfold step
    rw [h0, mul_zero, sub_zero, ramp_high hb]
    have ha : 0 < q*x := by positivity
    field_simp
    linarith only [h]
  · have h1 : ramp (q*x) = 0 := ite_eq_left hb
    unfold step
    rw [h0,h1,mul_zero,sub_zero,sub_zero]
    exact ramp_nonnegative _ (by positivity)

theorem positive_chain {a b c d e : ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (h3 : Flow 3 a b) (h2 : Flow 2 b c) (h1 : Flow 1 c d) (hi : Flow (-1) d e)
    (hp : Pos (step q 1 (step q q⁻¹ e))) :
    Pos (op q a) := by
  have ht := zero_lt_one.trans_le hq
  have h0 := ((hi.diff ht q⁻¹).diff ht 1).inv_step hq hp
  have hh : Flow ((1:ℕ):ℝ) c d := by simpa using h1
  have hl : Flow ((2:ℕ):ℝ) b c := by simpa using h2
  have hm : Flow ((3:ℕ):ℝ) a b := by simpa using h3
  have h1' := (((hh.diff ht q⁻¹).diff ht 1).diff ht q⁻¹).pow_step hq h0
  rw [pow_one] at h1'
  have h2' := ((((hl.diff ht q⁻¹).diff ht 1).diff ht q⁻¹).diff ht q).pow_step hq h1'
  have h3' := (((((hm.diff ht q⁻¹).diff ht 1).diff ht q⁻¹).diff ht q).diff ht
    (q^2)).pow_step hq h2'
  have he : three q 1 q⁻¹ q⁻¹ a = step q q⁻¹ (step q 1 (step q q⁻¹ a)) := by
    funext x
    unfold three step
    ring
  unfold op
  rw [he]
  exact h3'

theorem window_nonneg {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) : 0 ≤ window q x := by
  have hh := positive_chain hq flow_three flow_two flow_one flow_inv (two_steps hq) x hx
  suffices window q x = op q (fun y => -F y) x by rw [this]; exact hh
  have he (a : ℝ) (f : ℝ → ℝ) : step q a (fun y => -f y) = fun y => - step q a f y := by
    funext y
    unfold step
    ring
  simp only [window,op,three,he]

theorem folded_bounds {q x L U : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (ha : x ≤ 1)
    (hb : 1 ≤ q*x) (f : ℕ → ℝ)
    (h : ∀ j ∈ range 6, L ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ U) :
    L * plateau q ≤ ∑ j ∈ range 7, f j * signed q (x/q^j) ∧
    ∑ j ∈ range 7, f j * signed q (x/q^j) ≤ U * plateau q := by
  have hp := zero_lt_one.trans_le hq
  rw [folded_difference hq hx ha hb,← folded_mass hq hx ha hb,mul_sum,mul_sum]
  constructor
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j hj).1
      (window_nonneg hq (by positivity))
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j hj).2
      (window_nonneg hq (by positivity))

theorem ratio_example : plateau (16/15) = 22351/729000000 := by norm_num [plateau]

#print axioms two_steps
#print axioms positive_chain
#print axioms window_nonneg
#print axioms folded_bounds
#print axioms ratio_example
end Scott.Endpoint.Slice
