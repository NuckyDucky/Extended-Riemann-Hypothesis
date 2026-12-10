import Discriminant23GaussianPrimeBudget
import CylinderSmoothingBound

namespace ERH.ExternalResearch
open MeasureTheory Set
noncomputable section

def GaussianAreaBudget (b : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    DyadicPrimeWindow.windowPositiveArea (logGaussian b) 0 δ U ≤ Real.exp (κ*U)

theorem gaussian_area_transfer {b c : ℕ → ℝ}
    (hb : LSeriesSummable (fun n => (b n:ℂ)) 2)
    (hc : LSeriesSummable (fun n => (c n:ℂ)) 2)
    (herror : ∀ ε : ℝ, 0 < ε → ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      |logGaussian b u-logGaussian c u| ≤ C*Real.exp (ε*u))
    (hArea : GaussianAreaBudget c) : GaussianAreaBudget b := by
  have he : ∀ ε : ℝ, 0 < ε → ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      max (logGaussian b u) 0 ≤ max (logGaussian c u) 0+C*Real.exp (ε*u) := by
    intro ε hε
    obtain ⟨C,hC,h⟩ := herror ε hε
    refine ⟨C,hC,fun u hu => ?_⟩
    apply max_le
    · have hle := (le_abs_self (logGaussian b u-logGaussian c u)).trans (h u hu)
      linarith [le_max_left (logGaussian c u) 0]
    · exact add_nonneg (le_max_right _ _) (by positivity)
  have hG : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ,
      ∃ U ≥ t, 0 ≤ U ∧
        (∫ u in Icc U ((1+δ)*U), max (logGaussian c u) 0) ≤ Real.exp (κ*U) := by
    intro κ hκ hκ'
    obtain ⟨δ,hδ,hW⟩ := hArea κ hκ hκ'
    refine ⟨δ,hδ,fun t => ?_⟩
    obtain ⟨U,hU,h⟩ := hW (max t 0)
    refine ⟨U,(le_max_left _ _).trans hU,(le_max_right _ _).trans hU,?_⟩
    simpa [DyadicPrimeWindow.windowPositiveArea] using h
  have h := CylinderSmoothing.cofinal_area_transfer (logGaussian b) (logGaussian c)
    (logGaussian_positive_integrable hb) (logGaussian_positive_integrable hc) he hG
  intro κ hκ hκ'
  obtain ⟨δ,hδ,hW⟩ := h κ hκ hκ'
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨U,hU,_,h⟩ := hW t
  exact ⟨U,hU,by simpa [DyadicPrimeWindow.windowPositiveArea] using h⟩

end
end ERH.ExternalResearch

namespace FieldTarget
open ERH.ExternalResearch
noncomputable section

theorem fullGaussian_prime_area_equiv :
    GaussianAreaBudget fullHeatCoeff ↔ GaussianAreaBudget gaussianPrimeCoeff := by
  have hF := (fullHeatCoeff_hasSum (by norm_num : 1 < (2:ℂ).re)).LSeriesSummable
  have hP := (gaussian_prime_hasSum (by norm_num : 1 < (2:ℂ).re)).LSeriesSummable
  have hErr (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
        |logGaussian fullHeatCoeff u-logGaussian gaussianPrimeCoeff u| ≤ C*Real.exp (ε*u) := by
    obtain ⟨C,hC,h⟩ := gaussian_higher_subexponential ε hε
    refine ⟨C,hC,fun u hu => ?_⟩
    rw [fullGaussian_split,add_sub_cancel_left]
    exact h u hu
  have hErr' (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
        |logGaussian gaussianPrimeCoeff u-logGaussian fullHeatCoeff u| ≤ C*Real.exp (ε*u) := by
    obtain ⟨C,hC,h⟩ := hErr ε hε
    exact ⟨C,hC,fun u hu => by rw [abs_sub_comm]; exact h u hu⟩
  exact ⟨gaussian_area_transfer hP hF hErr',gaussian_area_transfer hF hP hErr⟩

/-- The old full-field receiver can now accept a budget involving rational
primes alone; all nonprime powers have been accounted for by an error bound. -/
theorem classFold_ne_zero_of_primeGaussianArea (h : GaussianAreaBudget gaussianPrimeCoeff)
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re < 1) :
    discriminant23CharacterFold w ≠ 0 :=
  classFold_ne_zero_of_fullGaussianArea (fullGaussian_prime_area_equiv.mpr h) hlo hhi

end
end FieldTarget

#print axioms ERH.ExternalResearch.gaussian_area_transfer
#print axioms FieldTarget.fullGaussian_prime_area_equiv
#print axioms FieldTarget.classFold_ne_zero_of_primeGaussianArea
