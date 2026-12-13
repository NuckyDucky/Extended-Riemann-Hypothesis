import DiskMatrixRational

/-!
# Two precision levels for the same nonconstant function

F(z) = 1 + iz. The measured linear coefficient is 3i/4 and the inverse
candidate is 1 − iz. At radii 1/4 and 1, the rational circle bound 5/2
encloses the analytic bound 2. Only the error allowance changes between tests.
-/

namespace FieldTarget.DiskMatrix.Demo

open Metric Complex

def measured : Fin 2 → ℚ × ℚ := ![(1,0), (0,3/4)]
def inverse : Fin 2 → ℚ × ℚ := ![(1,0), (0,-1)]
def fine : Fin 2 → ℚ := ![0, 1/4]
def coarse : Fin 2 → ℚ := ![0, 7/4]

theorem fine_pass :
    checkBound measured inverse fine (1/4) 1 (5/2) = 5/8 ∧
    passes measured inverse fine (1/4) 1 (5/2) = true := by
  decide +kernel

/-- Equality at the threshold is insufficient for the strict test. -/
theorem coarse_fail :
    checkBound measured inverse coarse (1/4) 1 (5/2) = 1 ∧
    passes measured inverse coarse (1/4) 1 (5/2) = false := by
  decide +kernel

noncomputable section

def F (z : ℂ) : ℂ := 1 + I * z

theorem circle_bound (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖F z‖ ≤ 2 := by
  have hz' : ‖z‖ = 1 := by simpa using hz
  exact (norm_add_le (1 : ℂ) (I * z)).trans (by norm_num [norm_mul, hz'])

theorem fine_encloses (i : ℕ) (hi : i < 2) :
    ‖jet F 0 i - column measured i‖ ≤ allow fine i := by
  have hd : deriv F 0 = I := by
    change deriv (fun x : ℂ => 1 + I * x) (0 : ℂ) = I
    simp
  interval_cases i
  · norm_num [jet, F, measured, column, value, fine, allow]
  · norm_num [jet, hd, measured, column, value, fine, allow]
    rw [show I - I * (3 / 4 : ℂ) = I * (1 / 4 : ℂ) by ring]
    norm_num [norm_mul]

theorem coarse_encloses (i : ℕ) (hi : i < 2) :
    ‖jet F 0 i - column measured i‖ ≤ allow coarse i := by
  refine (fine_encloses i hi).trans ?_
  interval_cases i <;> norm_num [allow, fine, coarse]

/-- A genuine application to an analytic function with inexact measurements. -/
theorem certified : ∀ z ∈ closedBall (0 : ℂ) (1/4), F z ≠ 0 := by
  have hF : DifferentiableOn ℂ F (closedBall 0 ((1 : ℚ) : ℝ)) := by
    unfold F
    fun_prop
  have hM : ∀ z ∈ sphere (0 : ℂ) ((1 : ℚ) : ℝ), ‖F z‖ ≤ 2 := by
    simpa using circle_bound
  simpa using no_zero_of_passes hF hM (by norm_num) fine_encloses fine_pass.2

end
end FieldTarget.DiskMatrix.Demo

#print axioms FieldTarget.DiskMatrix.Demo.fine_pass
#print axioms FieldTarget.DiskMatrix.Demo.coarse_fail
#print axioms FieldTarget.DiskMatrix.Demo.circle_bound
#print axioms FieldTarget.DiskMatrix.Demo.fine_encloses
#print axioms FieldTarget.DiskMatrix.Demo.coarse_encloses
#print axioms FieldTarget.DiskMatrix.Demo.certified
