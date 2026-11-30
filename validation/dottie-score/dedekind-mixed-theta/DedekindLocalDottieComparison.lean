import DedekindRelativeDottieSamples
import DedekindPoleRemovedDottie

/-! A signed comparison with a reference known to be nonzero on the
measuring disk detects zeros of the target at the original point. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Metric NumberField Set
open DedekindZetaZeroFree.AbelianQuotient SuperZeta.StirlingCorrection
open scoped ComplexConjugate

/-- The ratio of the two completed readings is holomorphic on the disk.
The sign bound for their cross product controls that ratio. -/
theorem mixedTheta_ne_zero_of_local_weighted_comparison
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {T M margin : ℝ} {n : ℕ} {W : ℂ → ℂ}
    (hM : 0 < M) (hm : 0 < margin)
    (hW : DifferentiableOn ℂ W (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)))
    (hBase : ∀ z ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n),
      mixedThetaCompletedReading K z ≠ 0)
    (hSign : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      ‖mixedThetaCompletedReading K z‖ ≤ M ∧
      (W z * (mixedThetaCompletedReading L z * conj (mixedThetaCompletedReading K z))).im ≤
        -margin)
    {w : ℂ} (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation L w ≠ 0 := by
  let D := closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)
  have hStrip : D ⊆ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
    intro z hz
    have h := dottieScaledRightDisk_strip hz
    exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h.1, h.2⟩
  let H := fun z => W z * (mixedThetaCompletedReading L z / mixedThetaCompletedReading K z)
  have hH : DifferentiableOn ℂ H D :=
    hW.mul (((mixedThetaCompletedReading_differentiableOn L).mono hStrip).div
      ((mixedThetaCompletedReading_differentiableOn K).mono hStrip) hBase)
  have hBoundary : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      (H z).im ≤ -(margin / M ^ 2) := by
    intro z hz
    obtain ⟨hNorm, hBound⟩ := hSign z hz
    have hProd : mixedThetaCompletedReading L z =
        (mixedThetaCompletedReading L z / mixedThetaCompletedReading K z) *
          mixedThetaCompletedReading K z :=
      (div_mul_cancel₀ _ (hBase z (sphere_subset_closedBall hz))).symm
    simpa only [H, ← neg_div] using relative_im_le_of_cross_product hProd hM hm hNorm hBound
  have hHne := dottie_disk_nonzero_of_local_signed_boundary hH
    (div_pos hm (pow_pos hM 2)) hBoundary hw
  intro hz
  have hs := hStrip hw
  have hz' := (mixedThetaCompletedReading_zero_iff L w hs.1 hs.2).mpr hz
  exact hHne (by simp [H, hz'])

theorem mixedTheta_ne_zero_of_local_cross_product_samples
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {T : ℝ} {n : ℕ} (hK : DedekindZetaRH K)
    (hsamples : HasDottieCompletedCrossProductSamples K L T n)
    {w : ℂ} (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation L w ≠ 0 := by
  obtain ⟨axis, M, margin, _, hM, hm, hSign⟩ :=
    mixedThetaCompleted_cross_product_boundary_of_samples K L hsamples
  refine mixedTheta_ne_zero_of_local_weighted_comparison K L hM hm
    (differentiableOn_const axis) (fun z hz hZero => ?_) hSign hw
  have h := dottieScaledRightDisk_strip hz
  have hlo := (by norm_num : (0 : ℝ) < 1 / 2).trans h.1
  have hBaseZero := (mixedThetaCompletedReading_zero_iff K z hlo h.2).mp hZero
  exact h.1.ne' (hK _ (mixedThetaContinuation_isDedekind K) z hlo h.2 hBaseZero)

/-- Each point in the remaining band has a measuring disk of its own. -/
def HasDottieCrossProductCoverToSevenEighths (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] : Prop :=
  ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 7 / 8 → 0 ≤ w.im →
    ∃ (T : ℝ) (n : ℕ),
      w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) ∧
      HasDottieCompletedCrossProductSamples K L T n

theorem dedekindZetaRH_of_local_cross_product_cover
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hK : DedekindZetaRH K) (hCover : HasDottieCrossProductCoverToSevenEighths K L) :
    DedekindZetaRH L := by
  apply (dedekindZetaRH_iff_seven_eighths_nonnegative_band L).mpr
  intro w hlo hhi him
  obtain ⟨T, n, hw, hsamples⟩ := hCover w hlo hhi him
  exact mixedTheta_ne_zero_of_local_cross_product_samples K L hK hsamples hw

/-- The same CM reading can serve as reference throughout the Galois family. -/
theorem allDedekindRH_of_CM_and_local_cross_product_covers
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    (hCM : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
      ∃ F : ℂ → ℂ, IsPoleRemovedDedekindZeta L F ∧
        ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0)
    (hCover : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L →
        HasDottieCrossProductCoverToSevenEighths K L) :
    ∀ (L : Type) [Field L] [NumberField L], DedekindZetaRH L := by
  obtain ⟨F, hF, hRight⟩ := hCM K
  have hK := dedekindZetaRH_of_poleRemoved_nonzero K hF hRight
  intro L _ _
  refine dedekindZetaRH_of_galois_twelfthRoot_fields (fun E _ _ _ hζ => ?_) L
  by_cases hc : IsCMField E
  · let : IsCMField E := hc
    obtain ⟨G, hG, hGE⟩ := hCM E
    exact dedekindZetaRH_of_poleRemoved_nonzero E hG hGE
  · exact dedekindZetaRH_of_local_cross_product_cover K E hK (hCover E hζ hc)

#check @allDedekindRH_of_CM_and_local_cross_product_covers
#print axioms mixedThetaCompleted_cross_product_boundary_of_samples
#print axioms mixedTheta_ne_zero_of_local_weighted_comparison
#print axioms mixedTheta_ne_zero_of_local_cross_product_samples
#print axioms dedekindZetaRH_of_local_cross_product_cover
#print axioms allDedekindRH_of_CM_and_local_cross_product_covers

end FieldTarget
