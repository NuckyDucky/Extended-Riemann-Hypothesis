import MellinDefs

namespace CylinderBand.Mellin

open MeasureTheory
open scoped FourierTransform SchwartzMap TemperedDistribution

noncomputable section

theorem integral_fourier_mul_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, 𝓕 f x * g x) = ∫ x : ℝ, f x * 𝓕 g x := by
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.lsmul ℂ ℂ) Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2) from continuous_inner) hf hg
  rw [hflip] at h
  exact h

/-- Agreement of the pointwise and Hilbert-space transforms when both representatives are L². -/
theorem fourier_toLp_eq {f g : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hfg : 𝓕 f = g) :
    𝓕 (hf₂.toLp f) = hg₂.toLp g := by
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM (E := ℝ) ℂ volume 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  simp only [Lp.toTemperedDistributionCLM_apply]
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext ψ
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
  calc
    _ = ∫ x : ℝ, f x * (𝓕 ψ) x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    _ = ∫ x : ℝ, 𝓕 f x * ψ x := by
      exact (integral_fourier_mul_swap hf ψ.integrable).symm
    _ = _ := by
      rw [hfg]
      apply integral_congr_ae
      filter_upwards [hg₂.coeFn_toLp] with x hx
      rw [hx, mul_comm]

end

end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.integral_fourier_mul_swap
#print axioms CylinderBand.Mellin.fourier_toLp_eq
