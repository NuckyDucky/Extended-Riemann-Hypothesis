import GreenAllSamples

/-! Center the common response interval at its midpoint. A zero-sum
complex test removes the entire common component. -/
namespace GreenOffsetCancel
open Finset PrimeHorn GreenWindowTensor GreenPreviousSigns GreenSquareSampling
open GreenSparseCylinder (grid grid_age)
open GreenSampleDrift (sample)

variable (P : PlaceChoices) {u v : ℝ} {Q : ℕ}

theorem midpoint (hu : 0 ≤ u) (hv : u ≤ v) (hq : 0 < Q) (hs : (Q:ℝ) ≤ Real.exp (u/2))
    (a : ℕ) :
    |R u v (sample P (grid Q a)) - (fit u v - 8*(u+3))| ≤ 8*(u+3) := by
  have e := (joint P (grid Q a) (fun _ => Nat.sub_le _ _) hu hv
    (fun k _ => (Nat.cast_le.mpr (grid_age a k hq)).trans hs)).2.2
  have h := linear (u := u) (hu.trans hv)
  exact abs_le.mpr ⟨by linarith only [e.2,h], by linarith only [e.1]⟩

theorem cancel (hu : 0 ≤ u) (hv : u ≤ v) (hq : 0 < Q) (hs : (Q:ℝ) ≤ Real.exp (u/2))
    (b : ℕ → ℂ) (hb : ∑ a ∈ range Q, b a = 0) :
    ‖∑ a ∈ range Q, b a * (R u v (sample P (grid Q a)) : ℂ)‖ ≤
      8*(u+3)*(∑ a ∈ range Q, ‖b a‖) := by
  let c := fit u v - 8*(u+3)
  have eq : (∑ a ∈ range Q, b a * (R u v (sample P (grid Q a)) : ℂ)) =
      ∑ a ∈ range Q, b a * (↑(R u v (sample P (grid Q a)) - c) : ℂ) := by
    simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul, hb, zero_mul, sub_zero]
  rw [eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (8*(u+3))]
  exact mul_le_mul_of_nonneg_left (midpoint P hu hv hq hs a) (norm_nonneg _)

theorem bound (hu : 0 ≤ u) (hv : u ≤ v) (hq : 0 < Q) (hs : (Q:ℝ) ≤ Real.exp (u/2))
    (b : ℕ → ℂ) (hb : ∑ a ∈ range Q, b a = 0) :
    ‖∑ a ∈ range Q, b a * (R u v (sample P (grid Q a)) : ℂ)‖ ≤
      16*(u+3)*(∑ a ∈ range Q, ‖b a‖) :=
  (cancel P hu hv hq hs b hb).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => norm_nonneg _))

theorem normalized (hu : 0 ≤ u) (hv : u ≤ v) (hq : 0 < Q) (hs : (Q:ℝ) ≤ Real.exp (u/2))
    (b : ℕ → ℂ) (hb : ∑ a ∈ range Q, b a = 0) (hd : ∀ a < Q, ‖b a‖ ≤ 1) :
    ‖(∑ a ∈ range Q, b a * (R u v (sample P (grid Q a)) : ℂ)) / (Q:ℂ)‖ ≤ 8*(u+3) := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0:ℝ) < Q)]
  refine (cancel P hu hv hq hs b hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using (sum_le_sum (s := range Q) fun a ha => hd a (mem_range.mp ha))

#print axioms midpoint
#print axioms cancel
#print axioms bound
#print axioms normalized
end GreenOffsetCancel
