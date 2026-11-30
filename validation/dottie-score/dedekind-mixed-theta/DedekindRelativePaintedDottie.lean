import DedekindRelativeGaloisArea
import DedekindRelativeDottie
import DedekindWeightedDottieSamples
import Discriminant23PaintedFrobenius

/-! Use both ordered quaternion readings for the completed field pair.
The inverse chart fixes the input before taking their quotient. -/

namespace FieldTarget

open Complex ArtinPrimitiveRootsConjecture Metric Set
open SuperZeta.StirlingCorrection
open private completedReading_eq_gamma_mul from DedekindRelativeDottie

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable {D : Set ℂ} {Address : Type*}

/-- The two slots retain the upper and lower completed readings at the
input recovered from the address. -/
def paintedCompletedReadings (chart : D ≃ Address) (ξ : Address) : Quaternion ℝ :=
  let w := (chart.symm ξ).val
  packPaint (mixedThetaCompletedReading L w) (mixedThetaCompletedReading K w)

theorem readPaint_paintedCompletedReadings (chart : D ≃ Address) (w : D) :
    chart.symm (chart w) = w ∧
      readPaint (paintedCompletedReadings K L chart (chart w)) =
        (mixedThetaCompletedReading L w.val, mixedThetaCompletedReading K w.val) :=
  ⟨chart.symm_apply_apply w, readPaint_at_reversible_chart chart
    (fun z ↦ mixedThetaCompletedReading L z.val) (fun z ↦ mixedThetaCompletedReading K z.val) w⟩

/-- Divide only after decoding both ordered readings. -/
def paintedCompletedQuotient (chart : D ≃ Address) (ξ : Address) : ℂ :=
  let readings := readPaint (paintedCompletedReadings K L chart ξ)
  readings.1 / readings.2

theorem paintedCompletedQuotient_eq_ratio (chart : D ≃ Address) (w : D) :
    paintedCompletedQuotient K L chart (chart w) =
      mixedThetaCompletedReading L w.val / mixedThetaCompletedReading K w.val := by
  unfold paintedCompletedQuotient
  rw [(readPaint_paintedCompletedReadings K L chart w).2]

/-- The quaternion readout is the completion-weighted quotient of the
same regularizations used by the relative prime-area theorem. -/
theorem paintedCompletedQuotient_eq_regularized (chart : D ≃ Address) (w : D)
    {RK RL : ℂ → ℂ}
    (hRK : ∀ s ≠ 1, RK s = (s - 1) * mixedThetaContinuation K s)
    (hRL : ∀ s ≠ 1, RL s = (s - 1) * mixedThetaContinuation L s)
    (hlo : 0 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient K L chart (chart w) =
      completedRelativeReading K L (fun s ↦ RL s / RK s) w.val := by
  have hw : w.val ≠ 1 := by
    intro h
    rw [h, one_re] at hhi
    exact (lt_irrefl _ hhi)
  rw [paintedCompletedQuotient_eq_ratio, completedReading_eq_gamma_mul L hlo hhi,
    completedReading_eq_gamma_mul K hlo hhi, completedRelativeReading, hRL _ hw, hRK _ hw,
    mul_div_mul_left _ _ (sub_ne_zero.mpr hw), mul_div_mul_comm]

theorem completedReading_ne_zero_of_dirichlet_of_abelian [IsAbelianGalois ℚ K]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) : mixedThetaCompletedReading K w ≠ 0 := by
  obtain ⟨RK, hRd, hR⟩ := exists_entire_dedekind_regularization (mixedThetaContinuation_isDedekind K)
  have hw : w ≠ 1 := by rintro rfl; norm_num at hhi
  intro hz
  have hZ := (mixedThetaCompletedReading_zero_iff K w (by linarith) hhi).mp hz
  apply dedekind_regularization_ne_zero_of_dirichlet_of_abelian K hD
    (mixedThetaContinuation_isDedekind K) hRd hR hlo
  rw [hR w hw, hZ, mul_zero]

theorem paintedCompletedQuotient_zero_iff [IsAbelianGalois ℚ K]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (chart : D ≃ Address) (w : D) (hlo : 1 / 2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient K L chart (chart w) = 0 ↔ mixedThetaContinuation L w.val = 0 := by
  rw [paintedCompletedQuotient_eq_ratio, div_eq_zero_iff,
    or_iff_left (completedReading_ne_zero_of_dirichlet_of_abelian K hD hlo hhi)]
  exact mixedThetaCompletedReading_zero_iff L w.val (by linarith) hhi

/-- A signed boundary reading in the reversible chart excludes a zero
at the original point of the Dottie disk. -/
theorem mixedTheta_ne_zero_of_painted_relative_dottie_boundary [IsAbelianGalois ℚ K]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (chart : D ≃ Address) {T margin : ℝ} {n : ℕ} {W : ℂ → ℂ}
    (hDisk : closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) ⊆ D)
    (hW : DifferentiableOn ℂ W (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)))
    (hm : 0 < margin)
    (hSign : ∀ z (hz : z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n)),
      (W z * paintedCompletedQuotient K L chart (chart ⟨z, hDisk (sphere_subset_closedBall hz)⟩)).im
        ≤ -margin)
    {w : ℂ} (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation L w ≠ 0 := by
  let disk := closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)
  let H (z : ℂ) := W z * (mixedThetaCompletedReading L z / mixedThetaCompletedReading K z)
  have hStrip : disk ⊆ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
    intro z hz
    have h := dottieScaledRightDisk_strip hz
    exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h.1, h.2⟩
  have hBase (z : ℂ) (hz : z ∈ disk) : mixedThetaCompletedReading K z ≠ 0 := by
    obtain ⟨hlo, hhi⟩ := dottieScaledRightDisk_strip hz
    exact completedReading_ne_zero_of_dirichlet_of_abelian K hD hlo hhi
  have hH : DifferentiableOn ℂ H disk := hW.mul
    (((mixedThetaCompletedReading_differentiableOn L).mono hStrip).div
      ((mixedThetaCompletedReading_differentiableOn K).mono hStrip) hBase)
  have hEdge : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n), (H z).im ≤ -margin := by
    intro z hz
    have h := hSign z hz
    rw [paintedCompletedQuotient_eq_ratio] at h
    exact h
  have hNoZero := dottie_disk_nonzero_of_local_signed_boundary hH hm hEdge hw
  intro hz
  have hRead := (mixedThetaCompletedReading_zero_iff L w (hStrip hw).1 (hStrip hw).2).mpr hz
  exact hNoZero (by simp [H, hRead])

#print axioms readPaint_paintedCompletedReadings
#print axioms paintedCompletedQuotient_eq_regularized
#print axioms completedReading_ne_zero_of_dirichlet_of_abelian
#print axioms paintedCompletedQuotient_zero_iff
#print axioms mixedTheta_ne_zero_of_painted_relative_dottie_boundary

end
end FieldTarget
