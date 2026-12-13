import DiskMatrixWeight
import DiskMatrixTail

/-!
# A finite matrix test for a closed disk

The input is the first m Taylor coefficients of F about c together with
an upper bound B for its norm on a larger circle. The proposed inverse
has rational real and imaginary coefficients. The tail term accounts for
every coefficient beyond row m−1.
-/

namespace FieldTarget.DiskMatrix

open Metric Finset Filter
open scoped Topology

noncomputable section

def residual {d : ℕ} (a : ℕ → ℂ) (b : Fin d → ℚ × ℚ) (r : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ‖row a (column b) i - (if i = 0 then 1 else 0)‖ * r^i

def score {d : ℕ} (a : ℕ → ℂ) (b : Fin d → ℚ × ℚ) (r R B : ℝ) (m : ℕ) : ℝ :=
  residual a b r m + tail (cap b R * B + 1) r R m

theorem residual_as_matrix {d : ℕ} (a : ℕ → ℂ) (b : Fin d → ℚ × ℚ) (r : ℝ) (m : ℕ) :
    residual a b r m =
      ∑ j : Fin m, ‖(lower a m).mulVec (fun i => column b i.val) j -
        (if j.val = 0 then 1 else 0)‖ * r ^ j.val := by
  simp only [mulVec_eq]
  exact (Fin.sum_univ_eq_sum_range (fun i =>
    ‖row a (column b) i - (if i = 0 then 1 else 0)‖ * r^i) m).symm

theorem residual_eq_mass {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    {d : ℕ} (b : Fin d → ℚ × ℚ) (r : ℝ) (m : ℕ) :
    residual (jet F c) b r m = mass (defect (dottieRationalWeight c b) F) c r m := by
  unfold residual mass
  apply sum_congr rfl
  intro i _
  rw [defect_jet ((dottieRationalWeight_differentiable c b).analyticAt c) hF, weight_jet]

theorem defect_diff {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall c R)) {d : ℕ} (b : Fin d → ℚ × ℚ) :
    DifferentiableOn ℂ (defect (dottieRationalWeight c b) F) (closedBall c R) :=
  ((dottieRationalWeight_differentiable c b).differentiableOn.mul hF).sub
    (differentiableOn_const _)

/-- The matrix score is an upper bound for the pointwise error of the inverse. -/
theorem defect_le_score {F : ℂ → ℂ} {c z : ℂ} {r R B : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (hB : ∀ w ∈ sphere c R, ‖F w‖ ≤ B) (hrR : r < R)
    (hz : z ∈ closedBall c r) {d : ℕ} (b : Fin d → ℚ × ℚ) (m : ℕ) :
    ‖dottieRationalWeight c b z * F z - 1‖ ≤ score (jet F c) b r R B m := by
  have hR := (dist_nonneg.trans (mem_closedBall.mp hz)).trans_lt hrR
  rw [score, residual_eq_mass (hF.analyticAt (closedBall_mem_nhds c hR))]
  refine norm_le_mass_add_tail (defect_diff hF b) ?_ hrR hz m
  intro w hw
  change ‖dottieRationalWeight c b w * F w - 1‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one]
  have hcap := norm_weight_le b (sphere_subset_closedBall hw)
  exact add_le_add_left (mul_le_mul hcap (hB w hw) (norm_nonneg _) ((norm_nonneg _).trans hcap)) 1

/-- A passing finite witness excludes every zero, including on the inside circle. -/
theorem no_zero {F : ℂ → ℂ} {c : ℂ} {r R B : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (hB : ∀ w ∈ sphere c R, ‖F w‖ ≤ B) (hrR : r < R)
    {d m : ℕ} {b : Fin d → ℚ × ℚ} (h : score (jet F c) b r R B m < 1) :
    ∀ z ∈ closedBall c r, F z ≠ 0 := by
  intro z hz hz0
  have hlt := (defect_le_score hF hB hrR hz b m).trans_lt h
  simp [hz0] at hlt

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.residual_as_matrix
#print axioms FieldTarget.DiskMatrix.residual_eq_mass
#print axioms FieldTarget.DiskMatrix.defect_diff
#print axioms FieldTarget.DiskMatrix.defect_le_score
#print axioms FieldTarget.DiskMatrix.no_zero
