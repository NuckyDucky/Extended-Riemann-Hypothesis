import Lib.Analytic.DirichletTheta.MellinTheta
import Mathlib

namespace ERH.ExternalResearch
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def gaussianMultiplier (s : ℂ) : ℂ := gaussianMellin (0:Fin 2) s

theorem gaussian_multiplier_formula {s : ℂ} (hs : 0 < s.re) :
    gaussianMultiplier s = Complex.Gammaℝ s / 2 := by
  simpa [gaussianMultiplier] using (gaussianMellin_eq (j := (0:Fin 2)) hs)

theorem gaussian_multiplier_ne_zero {s : ℂ} (hs : 0 < s.re) :
    gaussianMultiplier s ≠ 0 := by
  rw [gaussian_multiplier_formula hs]
  exact div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (by norm_num)

theorem gaussian_multiplier_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ gaussianMultiplier s := by
  unfold gaussianMultiplier
  exact (gaussianMellin_differentiableOn_and_bdd (j := (0:Fin 2))).1.analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 0 < z.re} from hs))

theorem gaussian_multiplier_positive_real {s : ℂ} (hs : 0 < s.re) (hi : s.im = 0) :
    0 < (gaussianMultiplier s).re ∧ (gaussianMultiplier s).im = 0 := by
  have he : (s.re:ℂ) = s := Complex.ext (by simp) (by simpa using hi.symm)
  have hcoe : ((Real.pi ^ (-s.re/2) * Real.Gamma (s.re/2) / 2 : ℝ):ℂ) =
      gaussianMultiplier s := by
    rw [gaussian_multiplier_formula hs,Complex.Gammaℝ_def,← he]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_cpow Real.pi_pos.le,Complex.ofReal_neg,Complex.ofReal_ofNat,
      ← Complex.Gamma_ofReal,Complex.ofReal_re]
  rw [← hcoe,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by linarith))) (by norm_num),rfl⟩

theorem gaussian_preserves_principal_part {F R Q : ℂ → ℂ} {ρ : ℂ} {m : ℕ}
    (hρ : 0 < ρ.re) (hm : 0 < m) (hR : AnalyticAt ℂ R ρ)
    (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, F s = (m:ℂ)/(s-ρ)+R s) :
    let c := (m:ℂ)*gaussianMultiplier ρ
    c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, gaussianMultiplier s * F s - Q s = c/(s-ρ)+W s := by
  dsimp only
  have hM := gaussian_multiplier_analyticAt hρ
  have hD : AnalyticAt ℂ (dslope gaussianMultiplier ρ) ρ := by
    obtain ⟨_,hp⟩ := hM
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (gaussian_multiplier_ne_zero hρ), ?_,
    fun s => dslope gaussianMultiplier ρ s * (m:ℂ) + gaussianMultiplier s * R s - Q s,
    ((hD.mul analyticAt_const).add (hM.mul hR)).sub hQ,?_⟩
  · intro hi
    obtain ⟨hr,hIm⟩ := gaussian_multiplier_positive_real hρ hi
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,hIm,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨mul_pos (Nat.cast_pos.mpr hm) hr,True.intro⟩
  · filter_upwards [hLoc,self_mem_nhdsWithin] with s hs hne
    change s ≠ ρ at hne
    rw [hs,dslope_of_ne _ hne,slope_def_field]
    ring

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.gaussian_multiplier_formula
#print axioms ERH.ExternalResearch.gaussian_multiplier_ne_zero
#print axioms ERH.ExternalResearch.gaussian_multiplier_analyticAt
#print axioms ERH.ExternalResearch.gaussian_multiplier_positive_real
#print axioms ERH.ExternalResearch.gaussian_preserves_principal_part
