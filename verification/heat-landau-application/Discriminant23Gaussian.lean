import GaussianPoleReceiver
import Discriminant23HeatLandau

namespace FieldTarget

open Complex ERH.ExternalResearch
noncomputable section

theorem fullGaussian_mellin {s : ℂ} (hs : 2 < s.re) :
    mellin (rawGaussian (fun n => (fullHeatCoeff n:ℂ))) s =
      gaussianMultiplier s * logDeriv discriminant23ClassFactor s := by
  rw [rawGaussian_mellin 2 (by norm_num) _ fullHeatCoeff_bound hs,
    (fullHeatCoeff_hasSum (by linarith : 1 < s.re)).LSeries_eq,gaussianMultiplier]

theorem fullGaussian_poleData :
    Deduction.PoleData (logGaussian fullHeatCoeff)
      (fun z => GaussianLandau.gaussianTransform fullHeatCoeff discriminant23ClassFactor
        (fun _ => 0) (z + ((1/2:ℝ):ℂ)))
      (DyadicPrimeWindow.shiftedZeros discriminant23ClassFactor (1/2)) := by
  apply GaussianLandau.gaussian_poleData_of_hasSum (B := 2)
  · norm_num
  · exact fullHeatCoeff_bound
  · exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  · exact fun _ _ => analyticAt_const
  · refine ⟨2, by norm_num, ?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by norm_num)).1
  · intro s hs
    simpa only [sub_zero] using fullHeatCoeff_hasSum hs

theorem classFold_ne_zero_of_fullGaussianArea
    (hArea : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, DyadicPrimeWindow.windowPositiveArea
        (logGaussian fullHeatCoeff) 0 δ U ≤ Real.exp (κ*U))
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re < 1) :
    discriminant23CharacterFold w ≠ 0 := by
  have hH : AnalyticOnNhd ℂ discriminant23ClassFactor {s : ℂ | (1/2:ℝ) < s.re} :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  have hne : ∃ s : ℂ, (1/2:ℝ) < s.re ∧ discriminant23ClassFactor s ≠ 0 := by
    refine ⟨2, by norm_num, ?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by norm_num)).1
  have h := GaussianLandau.nonzero_right_of_cofinal_gaussian_area
    (b := fullHeatCoeff) (H := discriminant23ClassFactor) (Q := fun _ => 0)
    (B := 2) (by norm_num) fullHeatCoeff_bound hH
    (fun _ _ => analyticAt_const) hne
    (fun _ hs => by simpa only [sub_zero] using fullHeatCoeff_hasSum hs)
    hArea hlo hhi
  exact fun hz => h ((discriminant23_classFactor_zero_iff_fold (by linarith)).mpr hz)

end
end FieldTarget

#print axioms FieldTarget.fullGaussian_mellin
#print axioms FieldTarget.fullGaussian_poleData
#print axioms FieldTarget.classFold_ne_zero_of_fullGaussianArea
