import DiskMatrixJet

/-! # Finite Taylor measurements with explicit tail bounds -/
namespace FieldTarget.DiskMatrix

open Metric Finset Filter
open scoped NNReal Topology

noncomputable section

def mass (D : ℂ → ℂ) (c : ℂ) (r : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ‖jet D c i‖ * r ^ i

def tail (M r R : ℝ) (m : ℕ) : ℝ :=
  M * (r/R)^m / (1 - r/R)

/-- The finite Taylor norm and the Cauchy remainder control the whole disk. -/
theorem norm_le_mass_add_tail {D : ℂ → ℂ} {c z : ℂ} {r R M : ℝ}
    (hD : DifferentiableOn ℂ D (closedBall c R))
    (hM : ∀ w ∈ sphere c R, ‖D w‖ ≤ M) (hrR : r < R)
    (hz : z ∈ closedBall c r) (m : ℕ) :
    ‖D z‖ ≤ mass D c r m + tail M r R m := by
  have hx : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hR := (norm_nonneg _).trans_lt (hx.trans_lt hrR)
  have h := contourTaylor_tail_le (R := ⟨R,hR.le⟩) hD hM hrR hx m
  simp only [add_sub_cancel] at h
  let p := ∑ i ∈ range m, contourTaylorCoeff D c R i * (z-c)^i
  refine (norm_le_norm_sub_add (D z) p).trans ?_
  rw [add_comm (mass D c r m)]
  refine add_le_add h ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  rw [norm_mul, contour_jet hR hD, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)

/-- Small error on the outer circle bounds every finite Taylor prefix at once. -/
theorem mass_le {D : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hD : DifferentiableOn ℂ D (closedBall c R))
    (hM : ∀ w ∈ sphere c R, ‖D w‖ ≤ M) (hM0 : 0 ≤ M)
    (hr : 0 ≤ r) (hrR : r < R) (m : ℕ) :
    mass D c r m ≤ M * (1-r/R)⁻¹ := by
  have hR := hr.trans_lt hrR
  have hq := div_nonneg hr hR.le
  have hq' := (div_lt_one hR).mpr hrR
  calc
    _ ≤ ∑ i ∈ range m, M * (r/R)^i := by
      apply sum_le_sum
      intro i _
      rw [← contour_jet hR hD]
      refine (mul_le_mul_of_nonneg_right
        (norm_contourTaylorCoeff_le hR hD.continuousOn hM i) (pow_nonneg hr i)).trans_eq ?_
      rw [div_eq_mul_inv, mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hasSum_geometric_of_lt_one hq hq').summable.sum_le_tsum
        (range m) (fun i _ => pow_nonneg hq i) |>.trans_eq
        (hasSum_geometric_of_lt_one hq hq').tsum_eq) hM0

theorem tail_zero {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (M : ℝ) :
    Tendsto (tail M r R) atTop (𝓝 0) := by
  have hR := hr.trans_lt hrR
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hR.le) ((div_lt_one hR).mpr hrR)
  change Tendsto (fun n : ℕ => M * (r/R)^n / (1-r/R)) atTop (𝓝 0)
  simpa only [mul_zero, zero_div] using (h.const_mul M).div_const (1-r/R)

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.norm_le_mass_add_tail
#print axioms FieldTarget.DiskMatrix.mass_le
#print axioms FieldTarget.DiskMatrix.tail_zero
