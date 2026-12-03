import SuperZeta.CylinderPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A height shift can vary with the prime. The real projection loses only
quadratic order in the difference between the two log radii. -/
namespace SuperZeta.CylinderPhase
noncomputable section

theorem projection_quadratic (a h v : ℝ) :
    |projection a h v - 1| ≤ 2 * h^2 * (v-a)^2 := by
  unfold projection
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)), mul_assoc, Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (h*(v-a)), Real.sin_sq_le_sq (x := h*(v-a))]

/-- The envelope is uniform in all shifts with h² ≤ p, including shifts
chosen independently at each green block. -/
theorem projection_adaptive_bound {p h v : ℝ} (hp : Real.pi < p)
    (hh : h^2 ≤ p) (hv : |v-Real.log p| ≤ Real.pi/(p-Real.pi)) :
    |projection (Real.log p) h v - 1| ≤
      (2*|2*Real.pi|)*(Real.pi/(p-Real.pi)) := by
  have hπ := Real.pi_pos
  have hd : 0 < p-Real.pi := sub_pos.mpr hp
  have hp0 : 0 < p := hπ.trans hp
  rw [abs_of_pos (by positivity : 0 < 2*Real.pi)]
  by_cases hb : 2*Real.pi ≤ p
  · have hsq : (v-Real.log p)^2 ≤ (Real.pi/(p-Real.pi))^2 := by
      rw [← sq_abs (v-Real.log p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    calc
      _ ≤ 2*h^2*(v-Real.log p)^2 := projection_quadratic ..
      _ ≤ 2*p*(Real.pi/(p-Real.pi))^2 := by gcongr
      _ = (p/(p-Real.pi)) * (2*Real.pi*(Real.pi/(p-Real.pi))) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ 2 * (2*Real.pi*(Real.pi/(p-Real.pi))) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  · have small : |projection (Real.log p) h v - 1| ≤ 2 := by
      unfold projection
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (2*h*(v-Real.log p))],
        by linarith [Real.cos_le_one (2*h*(v-Real.log p))]⟩
    apply small.trans
    rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith [Real.two_le_pi, sq_nonneg (Real.pi-1)]

end
end SuperZeta.CylinderPhase

#print axioms SuperZeta.CylinderPhase.projection_quadratic
#print axioms SuperZeta.CylinderPhase.projection_adaptive_bound
