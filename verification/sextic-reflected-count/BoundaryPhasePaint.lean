import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BoundaryPhasePaint

open Complex

/-- Painting by an exponential shifts the logarithmic derivative by a constant. -/
theorem painted_log_derivative (h c w : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f w) (hw : f w ≠ 0) :
    deriv (fun z ↦ exp (-h * (z-c)) * f z) w / (exp (-h * (w-c)) * f w) =
      deriv f w / f w - h := by
  have he : HasDerivAt (fun z : ℂ ↦ exp (-h * (z-c))) (exp (-h*(w-c)) * (-h)) w := by
    simpa using (((hasDerivAt_id w).sub_const c).const_mul (-h)).cexp
  change deriv ((fun z : ℂ ↦ exp (-h * (z-c))) * f) w / _ = _
  rw [(he.mul hf.hasDerivAt).deriv]
  field_simp [exp_ne_zero, hw]
  ring

/-- On the mirrored vertical edges, the real part of a constant slope adds
on one side what it subtracts on the other. It cannot lower their forward sum. -/
theorem vertical_paint_minimum (v a : ℝ) :
    2 * max v 0 ≤ max (v - a) 0 + max (v + a) 0 := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left hv]
    linarith only [le_max_left (v-a) 0, le_max_left (v+a) 0]
  · rw [max_eq_right hv, mul_zero]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem paired_forward_min (u v m b : ℝ)
    (hlo : min u v ≤ m) (hhi : m ≤ max u v) :
    max (u-m) 0 + max (m-v) 0 ≤ max (u-b) 0 + max (b-v) 0 := by
  have hub := le_max_left (u-b) 0
  have hbv := le_max_left (b-v) 0
  rcases le_total u v with h | h
  · rw [min_eq_left h] at hlo
    rw [max_eq_right h] at hhi
    rw [max_eq_right (sub_nonpos.mpr hlo), max_eq_right (sub_nonpos.mpr hhi), zero_add]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    rw [max_eq_left (sub_nonneg.mpr hhi), max_eq_left (sub_nonneg.mpr hlo)]
    linarith only [hub, hbv]

/-- Pair the lower edge's slope ceilings with the upper edge's slope floors.
When each pair brackets m, m minimizes the certified horizontal forward-travel
bound among all constant imaginary paints. Equal-width cells have equal weight. -/
theorem horizontal_paint_minimum {n : ℕ} (bottom top : Fin n → ℝ)
    (pair : Equiv.Perm (Fin n)) (m b : ℝ)
    (hlo : ∀ i, min (bottom i) (top (pair i)) ≤ m)
    (hhi : ∀ i, m ≤ max (bottom i) (top (pair i))) :
    (∑ i, max (bottom i - m) 0) + (∑ i, max (m - top i) 0) ≤
      (∑ i, max (bottom i - b) 0) + (∑ i, max (b - top i) 0) := by
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    paired_forward_min (bottom i) (top (pair i)) m b (hlo i) (hhi i))
  have perm (x : ℝ) : (∑ i, max (x-top (pair i)) 0) = ∑ i, max (x-top i) 0 :=
    Equiv.sum_comp pair (fun j ↦ max (x - top j) 0)
  simpa only [Finset.sum_add_distrib, perm] using hp

end BoundaryPhasePaint

#print axioms BoundaryPhasePaint.painted_log_derivative
#print axioms BoundaryPhasePaint.vertical_paint_minimum
#print axioms BoundaryPhasePaint.horizontal_paint_minimum
