import DedekindLocalDottieComparison
import Discriminant23PrimeAreaClosure
import DedekindDiscriminant23ThirtyOneCount

/-! The CM reference, one cofinal prime-area estimate and the signed disks
work together at the same points of the actual discriminant-23 sextic. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField Set
open SuperZeta.StirlingCorrection

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

theorem discriminant23_quadratic_isCMField : IsCMField F23 := by
  let : IsTotallyComplex F23 := discriminant23_quadratic_totallyComplex
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let : IsAbelianGalois ℚ F23 := IsAbelianGalois.of_isCyclic ℚ F23
  exact inferInstance

theorem discriminant23_completedReading_eq_base_mul_character_sq (w : ℂ)
    (h0 : 0 < w.re) (h1 : w.re < 1) :
    mixedThetaCompletedReading L23 w =
      mixedThetaCompletedReading F23 w * discriminant23CharacterFold w ^ 2 := by
  simp only [mixedThetaCompletedReading,
    discriminant23_signedReading_eq_base_mul_character_sq w h0 h1, div_eq_mul_inv]
  ring

/-- Clearing the quadratic base makes the relative Dottie reading exactly
the square of the class-character reading at the same point. -/
theorem discriminant23_relative_reading_eq_character_sq
    (hBase : DedekindZetaRH F23) {w : ℂ}
    (hlo : 1 / 2 < w.re) (hhi : w.re < 1) :
    mixedThetaCompletedReading L23 w / mixedThetaCompletedReading F23 w =
      discriminant23CharacterFold w ^ 2 := by
  have h0 := (by norm_num : (0 : ℝ) < 1 / 2).trans hlo
  have hB : mixedThetaCompletedReading F23 w ≠ 0 := by
    intro hz
    exact hlo.ne' (hBase _ (mixedThetaContinuation_isDedekind F23) w h0 hhi
      ((mixedThetaCompletedReading_zero_iff F23 w h0 hhi).mp hz))
  apply (div_eq_iff hB).mpr
  rw [discriminant23_completedReading_eq_base_mul_character_sq w h0 hhi, mul_comm]

/-- Signed Dottie samples in the inner part of the remaining band.
The reference is the actual quadratic subfield. -/
def HasDiscriminant23InnerDottieCover (κ : ℝ) : Prop :=
  ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 1 / 2 + κ → 31 < w.im →
    ∃ (T : ℝ) (n : ℕ),
      w ∈ Metric.closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) ∧
      HasDottieCompletedCrossProductSamples F23 L23 T n

/-- One exponent for the cofinal prime-area bound suffices above its
cutoff when signed Dottie disks cover the remaining inner band. -/
theorem discriminant23_dedekindRH_of_base_and_split_band
    (hBase : DedekindZetaRH F23) {κ δ : ℝ}
    (hκ : 0 < κ) (hκedge : κ ≤ 3 / 8) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U))
    (hInner : HasDiscriminant23InnerDottieCover κ) :
    DedekindZetaRH L23 := by
  apply discriminant23_dedekindRH_iff_base_and_character_above_thirty_one.mpr
  refine ⟨hBase, ?_⟩
  intro w hlo hhi hheight
  by_cases hCut : 1 / 2 + κ < w.re
  · exact discriminant23_classFold_ne_zero_of_cofinal_prime_area hκ
      (by linarith only [hκedge]) hδ hArea hCut
  · obtain ⟨T, n, hw, hSamples⟩ := hInner w hlo (le_of_not_gt hCut) hheight
    have hTop := mixedTheta_ne_zero_of_local_cross_product_samples F23 L23 hBase hSamples hw
    intro hChar
    exact hTop ((discriminant23_dedekind_zero_iff_base_or_character w
      (by linarith only [hlo]) (by linarith only [hhi])).mpr (Or.inr hChar))

theorem discriminant23_dedekindRH_of_CM_and_split_band
    (hCM : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      ∃ F : ℂ → ℂ, IsPoleRemovedDedekindZeta K F ∧
        ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hκedge : κ ≤ 3 / 8) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U))
    (hInner : HasDiscriminant23InnerDottieCover κ) :
    DedekindZetaRH L23 := by
  let : IsCMField F23 := discriminant23_quadratic_isCMField
  obtain ⟨F, hF, hRight⟩ := hCM F23
  exact discriminant23_dedekindRH_of_base_and_split_band
    (dedekindZetaRH_of_poleRemoved_nonzero F23 hF hRight) hκ hκedge hδ hArea hInner

theorem discriminant23_dedekindRH_of_dirichlet_right_and_split_band
    (hD : ∀ (χ : DirichletCharacter ℂ 23) (w : ℂ),
      1 / 2 < w.re → (χ ≠ 1 ∨ w ≠ 1) → χ.LFunction w ≠ 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hκedge : κ ≤ 3 / 8) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U))
    (hInner : HasDiscriminant23InnerDottieCover κ) :
    DedekindZetaRH L23 := by
  exact discriminant23_dedekindRH_of_base_and_split_band
    (dedekindZetaRH_of_cyclotomic_embedding_of_dirichlet_right 23 F23
      discriminant23_cyclotomicEmbedding hD) hκ hκedge hδ hArea hInner

#print HasDiscriminant23InnerDottieCover
#check @discriminant23_dedekindRH_of_CM_and_split_band
#check @discriminant23_dedekindRH_of_dirichlet_right_and_split_band
#print axioms discriminant23_quadratic_isCMField
#print axioms discriminant23_completedReading_eq_base_mul_character_sq
#print axioms discriminant23_relative_reading_eq_character_sq
#print axioms discriminant23_dedekindRH_of_base_and_split_band
#print axioms discriminant23_dedekindRH_of_CM_and_split_band
#print axioms discriminant23_dedekindRH_of_dirichlet_right_and_split_band

end
end FieldTarget
