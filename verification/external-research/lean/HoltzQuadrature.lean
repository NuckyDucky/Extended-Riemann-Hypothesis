import Mathlib

namespace ERH.ExternalResearch.Holtz

open scoped BigOperators

/-- The finite endpoint correction when the trapezoid sum is compared
with the left-endpoint sum. This is independent of the arithmetic reading. -/
theorem trapezoid_endpoint_correction (f : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f j + f (j + 1)) / 2) =
      (∑ j ∈ Finset.range N, f j) + (f N - f 0) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ, Nat.succ_eq_add_one, ih]
      ring

/-- Finite complex quadrature errors combine with their signed local
differences intact before taking the global norm. -/
theorem finite_quadrature_error_le {ι : Type*} (S : Finset ι)
    (I T : ι → ℂ) (E : ι → ℝ)
    (h : ∀ i ∈ S, ‖I i - T i‖ ≤ E i) :
    ‖(∑ i ∈ S, I i) - (∑ i ∈ S, T i)‖ ≤ ∑ i ∈ S, E i := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.trapezoid_endpoint_correction
#print axioms ERH.ExternalResearch.Holtz.finite_quadrature_error_le
