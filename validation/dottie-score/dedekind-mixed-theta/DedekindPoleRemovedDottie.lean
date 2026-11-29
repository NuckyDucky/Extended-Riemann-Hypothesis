import DedekindWeightedDottieCompleteness
import DedekindTwelfthRootTarget
import DedekindDiscriminant23ThirtyOneCount
import RayHeckeDedekindTransfer

/-!
AxiomMath/erh-totally-real, `New.IsEntireRayHeckeL` at the principal
unit-modulus character, uses the pole-removed ideal series below.
The continuation and disk arguments take the analytic result as a premise.
-/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DedekindZetaZeroFree IsDedekindDomain NumberField
open DedekindZetaZeroFree.AbelianQuotient
open SuperZeta.StirlingCorrection
open scoped NumberField

noncomputable section

/-- The principal unit-modulus normalization used for the pole-removed zeta. -/
def IsPoleRemovedDedekindZeta (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
    ∀ w : ℂ, 1 < w.re → F w = (w - 1) * NumberField.dedekindZeta K w

theorem poleRemovedDedekind_eq_mul_continuation
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F)
    {w : ℂ} (hw : w ≠ 1) :
    F w = (w - 1) * mixedThetaContinuation K w := by
  let Z (w : ℂ) := F w / (w - 1)
  have hZ : IsDedekindZeta K Z := by
    constructor
    · exact hF.1.differentiableOn.div
        (differentiable_id.sub (differentiable_const 1)).differentiableOn
        (fun _ hz ↦ sub_ne_zero.mpr hz)
    · intro z hz
      have hz₁ : z ≠ 1 := by
        rintro rfl
        norm_num at hz
      change F z / (z - 1) = _
      rw [hF.2 z hz, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz₁)]
  have hEq := continuation_eq_off_one hZ (mixedThetaContinuation_isDedekind K) hw
  change F w / (w - 1) = _ at hEq
  exact ((div_eq_iff (sub_ne_zero.mpr hw)).mp hEq).trans (mul_comm _ _)

theorem mixedTheta_ne_zero_iff_poleRemoved
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F)
    {w : ℂ} (hw : w ≠ 1) :
    mixedThetaContinuation K w ≠ 0 ↔ F w ≠ 0 := by
  rw [poleRemovedDedekind_eq_mul_continuation K hF hw, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨sub_ne_zero.mpr hw, h⟩, And.right⟩

theorem dedekindZetaRH_of_poleRemoved_nonzero
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F)
    (hRight : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0) :
    DedekindZetaRH K := by
  apply (dedekindZetaRH_iff_seven_eighths_nonnegative_band K).mpr
  intro w hlo hhi _
  have hlt : w.re < 1 := by linarith
  have hw : w ≠ 1 := by
    rintro rfl
    norm_num at hlt
  exact (mixedTheta_ne_zero_iff_poleRemoved K hF hw).mpr (hRight w hlo hlt)

/-- A nonvanishing pole-removed reading on a chosen disk gives the same
finite rational weighted sample certificate as the mixed-theta continuation. -/
theorem dottie_weighted_samples_of_poleRemoved_nonzero_on_disk
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F)
    (T : ℝ) (n : ℕ)
    (hDisk : ∀ w ∈ Metric.closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n),
      F w ≠ 0) : HasDottieCompletedWeightedSamples K T n := by
  apply (dottie_completed_weighted_samples_iff_nonzero K T n).mpr
  intro w hw
  have hlt := (dottieScaledRightDisk_strip hw).2
  have hw₁ : w ≠ 1 := by
    rintro rfl
    norm_num at hlt
  exact (mixedTheta_ne_zero_iff_poleRemoved K hF hw₁).mpr (hDisk w hw)

/-- The pole-removed quadratic-base theorem supplies the base input of the
actual discriminant-23 sextic criterion. -/
theorem discriminant23_dedekindRH_iff_character_above_thirty_one_of_poleRemoved
    {F : ℂ → ℂ}
    (hF : IsPoleRemovedDedekindZeta (discriminant23QuadraticSubfield : Type) F)
    (hRight : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0) :
    DedekindZetaRH Discriminant23GaloisField ↔ ∀ w : ℂ,
      1 / 2 < w.re → w.re ≤ 7 / 8 → 31 < w.im → discriminant23CharacterFold w ≠ 0 :=
  discriminant23_dedekindRH_iff_base_and_character_above_thirty_one.trans
    (and_iff_right (dedekindZetaRH_of_poleRemoved_nonzero _ hF hRight))

/-- The CM pole-removed theorem restricts the remaining weighted sample
coverage to non-CM fields in the already reduced Galois family. -/
theorem allDedekindRH_iff_twelfthRoot_nonCM_weighted_samples
    (hCM : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
      ∃ F : ℂ → ℂ, IsPoleRemovedDedekindZeta L F ∧
        ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0) :
    (∀ (K : Type) [Field K] [NumberField K], DedekindZetaRH K) ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L →
          HasDottieCompletedWeightedSamplesToSevenEighths L := by
  constructor
  · intro h L _ _ _ _ _
    exact (dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths L).mp (h L)
  · intro h K _ _
    refine dedekindZetaRH_of_galois_twelfthRoot_fields (fun L _ _ _ hRoot ↦ ?_) K
    by_cases hc : IsCMField L
    · let : IsCMField L := hc
      obtain ⟨F, hF, hRight⟩ := hCM L
      exact dedekindZetaRH_of_poleRemoved_nonzero L hF hRight
    · exact (dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths L).mpr
        (h L hRoot hc)

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsAbelianGalois K E]

private instance : CommGroup (E ≃ₐ[K] E) :=
  { (inferInstance : Group (E ≃ₐ[K] E)) with mul_comm := fun σ τ ↦ mul_comm' σ τ }

/-- Given an abelian extension and a character of its Galois group, the
Artin match away from the original ray modulus suffices to transfer
Dedekind nonvanishing back to that ray character at the same input. -/
theorem rayHecke_ne_zero_of_character_field
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (χ : RayClassCharacter K m)
    (ρ : ComplexDual (E ≃ₐ[K] E))
    (hArtin : ∀ (p : HeightOneSpectrum (𝓞 K)),
      p ∉ (narrowIdealModulus K m hm).finitePart.support →
      ∀ W : HeightOneSpectrum (𝓞 E), W.asIdeal.LiesOver p.asIdeal →
        χ p.asIdeal = primeArtinValue ρ W)
    {w : ℂ} (hw : 0 < w.re) (hw₁ : w ≠ 1) (hE : mixedThetaContinuation E w ≠ 0) :
    rayHeckeContinuation hm χ w ≠ 0 := by
  obtain ⟨m₀, χ₀, hm₀, _, _, _, hPrime⟩ := conductorRayRealization K E
  let S := (narrowIdealModulus K m hm).finitePart.support
  have hZero : ∀ p ∈ S, χ p.asIdeal = 0 :=
    HeckeCorollary.rayCharacter_eq_zero_of_mem_modulus_support K m hm χ
  have hAgree : ∀ p ∉ S, χ p.asIdeal = χ₀ ρ p.asIdeal := by
    intro p hp
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 E) p.asIdeal
    let W : HeightOneSpectrum (𝓞 E) :=
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
    exact (hArtin p hp W Q.2.2).trans (hPrime ρ p W Q.2.2).symm
  let C := HeckeCorollary.finiteEulerCorrection K (χ₀ ρ) S
  have hFactor : Set.EqOn (rayHeckeContinuation hm χ)
      (fun z ↦ rayHeckeContinuation (hm₀ ρ) (χ₀ ρ) z * C z) ({1}ᶜ : Set ℂ) := by
    apply rayHeckeContinuation_eqOn_of_right_match hm χ
      ((rayHeckeContinuation_differentiableOn (hm₀ ρ) (χ₀ ρ)).mul
        (HeckeCorollary.finiteEulerCorrection_differentiable K (χ₀ ρ) S).differentiableOn)
    intro z hz
    change rayHeckeContinuation hm χ z = rayHeckeContinuation (hm₀ ρ) (χ₀ ρ) z * C z
    rw [rayHeckeContinuation_eq_series hm χ hz, rayHeckeContinuation_eq_series (hm₀ ρ) (χ₀ ρ) hz]
    exact HeckeCorollary.rayCharacter_eulerCorrection K m (m₀ ρ) hm (hm₀ ρ)
      χ (χ₀ ρ) S hZero hAgree z hz
  have hEuler := HeckeCorollary.finiteEulerCorrection_ne_zero K (χ₀ ρ)
    (rayCharacter_norm_le_one K (m₀ ρ) (hm₀ ρ) (χ₀ ρ)) S w hw
  rw [dedekindContinuation_eq_rayHecke_product_of_local_factors K E m₀ χ₀ hm₀ hPrime hw₁] at hE
  rw [hFactor hw₁]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mp hE ρ (Finset.mem_univ ρ)) hEuler

theorem rayHecke_ne_zero_of_character_field_dottie_samples
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (χ : RayClassCharacter K m)
    (ρ : ComplexDual (E ≃ₐ[K] E))
    (hArtin : ∀ (p : HeightOneSpectrum (𝓞 K)),
      p ∉ (narrowIdealModulus K m hm).finitePart.support →
      ∀ W : HeightOneSpectrum (𝓞 E), W.asIdeal.LiesOver p.asIdeal →
        χ p.asIdeal = primeArtinValue ρ W)
    {T : ℝ} {n : ℕ} (hSamples : HasDottieCompletedWeightedSamples E T n)
    {w : ℂ} (hw : w ∈ Metric.closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    rayHeckeContinuation hm χ w ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := dottieScaledRightDisk_strip hw
  have hw₁ : w ≠ 1 := by
    rintro rfl
    norm_num at hhi
  exact rayHecke_ne_zero_of_character_field K E hm χ ρ hArtin (by linarith) hw₁
    ((dottie_completed_weighted_samples_iff_nonzero E T n).mp hSamples w hw)

#check @discriminant23_dedekindRH_iff_character_above_thirty_one_of_poleRemoved
#check @allDedekindRH_iff_twelfthRoot_nonCM_weighted_samples
#check @rayHecke_ne_zero_of_character_field_dottie_samples
#print axioms poleRemovedDedekind_eq_mul_continuation
#print axioms mixedTheta_ne_zero_iff_poleRemoved
#print axioms dedekindZetaRH_of_poleRemoved_nonzero
#print axioms dottie_weighted_samples_of_poleRemoved_nonzero_on_disk
#print axioms discriminant23_dedekindRH_iff_character_above_thirty_one_of_poleRemoved
#print axioms allDedekindRH_iff_twelfthRoot_nonCM_weighted_samples
#print axioms rayHecke_ne_zero_of_character_field
#print axioms rayHecke_ne_zero_of_character_field_dottie_samples

end
end FieldTarget
