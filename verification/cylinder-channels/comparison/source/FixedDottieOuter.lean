import FixedDottieCriterion

/-! # Uniform control of the completed reading on enlarged Dottie disks

Adding half a tick to each radius keeps the disk inside the open right half
of the strip. The resulting ratio and the bound on the pole term are
independent of both the level and the row.
-/

namespace FieldTarget.FixedDottieMesh

open Complex Metric MeasureTheory Set ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def outer (a : Address) : ℝ := (63 / 2) * tick a.1

theorem size_lt_outer (a : Address) : size a < outer a := by
  rw [size, radius_eq, outer]
  linarith only [tick_pos a.1]

theorem size_pos (a : Address) : 0 < size a := by
  rw [size, radius_eq]
  exact mul_pos (by norm_num) (tick_pos _)

theorem ratio (a : Address) : size a / outer a = 62 / 63 := by
  rw [div_eq_iff (size_pos a |>.trans (size_lt_outer a)).ne', size, radius_eq, outer]
  ring

theorem outer_strip (a : Address) {z : ℂ} (hz : z ∈ closedBall (point a) (outer a)) :
    1 / 2 < z.re ∧ z.re ≤ 255 / 256 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (abs_re_le_norm _).trans hz
  rw [sub_re, point, center_re, outer, abs_le] at h
  have ht : tick a.1 ≤ 1 / 128 := by
    rw [tick_eq]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 32 by norm_num) (n := a.1)]
  exact ⟨by linarith only [h.1, tick_pos a.1], by linarith only [h.2, ht]⟩

variable (K : Type) [Field K] [NumberField K]

def fieldCap : ℝ :=
  2 * (∫ t : ℝ in Ioi 1, ‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖) +
    (65536 / 255) * ‖(Theta.mixedThetaPair K).f₀‖

theorem outer_diff (a : Address) :
    DifferentiableOn ℂ (mixedThetaCompletedReading K) (closedBall (point a) (outer a)) := by
  apply (mixedThetaCompletedReading_differentiableOn K).mono
  intro z hz
  obtain ⟨hl, hu⟩ := outer_strip a hz
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The real product x(1-x) decreases from 1/2 to 255/256. Bounding
both factors at the same x gives a lower bound of 255/65536. -/
theorem outer_bound (a : Address) :
    ∀ z ∈ closedBall (point a) (outer a), ‖mixedThetaCompletedReading K z‖ ≤ fieldCap K := by
  intro z hz
  obtain ⟨hl, hu⟩ := outer_strip a hz
  have h₀ : 0 < z.re := by linarith only [hl]
  have h₁ : z.re < 1 := by linarith only [hu]
  have hM := mixedTheta_mellin_tail_le K 1 le_rfl z h₀.le h₁.le
  simp only [mixedThetaTruncation, intervalIntegral.integral_same, sub_zero] at hM
  have hd : 255 / 65536 ≤ ‖z * (1 - z)‖ := by
    rw [norm_mul]
    have hp : 255 / 65536 ≤ z.re * (1 - z.re) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z.re - 1 / 256 by linarith only [hl])]
    have hq : 1 - z.re ≤ ‖1 - z‖ := by
      simpa only [sub_re, one_re] using (le_abs_self _).trans (abs_re_le_norm (1 - z))
    exact hp.trans (mul_le_mul ((le_abs_self _).trans (abs_re_le_norm z)) hq
      (sub_nonneg.mpr h₁.le) (norm_nonneg _))
  rw [mixedThetaCompletedReading_eq_mellin K z h₀ h₁, fieldCap]
  refine (norm_sub_le _ _).trans (add_le_add hM ?_)
  rw [norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hd).trans_eq ?_
  ring

theorem outer_nonzero (h : DedekindZetaRH K) (a : Address) :
    ∀ z ∈ closedBall (point a) (outer a), mixedThetaCompletedReading K z ≠ 0 := by
  intro z hz hz0
  obtain ⟨hl, hu⟩ := outer_strip a hz
  have h₀ : 0 < z.re := by linarith only [hl]
  have h₁ : z.re < 1 := by linarith only [hu]
  exact (ne_of_gt hl) (h (mixedThetaContinuation K) (mixedThetaContinuation_isDedekind K)
    z h₀ h₁ ((mixedThetaCompletedReading_zero_iff K z h₀ h₁).mp hz0))

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.size_lt_outer
#print axioms FieldTarget.FixedDottieMesh.size_pos
#print axioms FieldTarget.FixedDottieMesh.ratio
#print axioms FieldTarget.FixedDottieMesh.outer_strip
#print axioms FieldTarget.FixedDottieMesh.outer_diff
#print axioms FieldTarget.FixedDottieMesh.outer_bound
#print axioms FieldTarget.FixedDottieMesh.outer_nonzero
