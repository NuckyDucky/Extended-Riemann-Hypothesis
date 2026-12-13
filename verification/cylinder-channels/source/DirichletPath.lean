import DirichletPathBounds
import GaussianDirichletVerticalGrowth

namespace CylinderBand.Mellin
open MeasureTheory Set Filter Finset Asymptotics
open scoped Classical FourierTransform
noncomputable section

private theorem dirichletCoeff_sum_norm_bigO {N : ℕ} (χ : DirichletCharacter ℂ N)
    {r : ℝ} (hr : 1 < r) :
    (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ‖dirichletCoeff χ n‖) =O[atTop]
      fun m => (m:ℝ)^r := by
  have hε : 0 < r-1 := sub_pos.mpr hr
  refine Asymptotics.IsBigO.of_bound (1/(r-1)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hlog : (r-1) * Real.log m ≤ (m:ℝ)^(r-1) := by
    rw [Real.rpow_def_of_pos hm₀, mul_comm (Real.log _)]
    linarith only [Real.add_one_le_exp ((r-1)*Real.log m)]
  have hlog' : Real.log m ≤ 1/(r-1) * (m:ℝ)^(r-1) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
    linarith only [hlog]
  have hpow : (m:ℝ) * (m:ℝ)^(r-1) = (m:ℝ)^r := by
    nth_rw 1 [← Real.rpow_one (m:ℝ)]
    rw [← Real.rpow_add hm₀, show 1+(r-1)=r by ring]
  have hsum : (∑ n ∈ Finset.Icc 1 m, ‖dirichletCoeff χ n‖) ≤ (m:ℝ) * Real.log m := by
    simpa only [Nat.floor_natCast] using dirichletPrefix_normSum_le χ hm₁
  simp only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    abs_of_pos (Real.rpow_pos_of_pos hm₀ r)]
  refine hsum.trans ((mul_le_mul_of_nonneg_left hlog' hm₀.le).trans_eq ?_)
  rw [mul_left_comm, hpow]

theorem integral_dampedDirichletPrefix {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Ioi (0:ℝ), dirichletPrefix χ (Real.exp u) * Complex.exp (-s * (u:ℂ))) =
      LSeries (dirichletCoeff χ) s / s := by
  let r := (1+s.re)/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrs : r < s.re := by dsimp [r]; linarith
  have hs₀ : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    linarith
  have hL := LSeries_eq_mul_integral' (dirichletCoeff χ) (zero_le_one.trans hr.le) hrs
    (dirichletCoeff_sum_norm_bigO χ hr)
  let g (v : ℝ) := dirichletPrefix χ v * (v:ℂ)^(-(s+1))
  have hsubst :
      (∫ u in Ioi (0:ℝ), dirichletPrefix χ (Real.exp u) * Complex.exp (-s * (u:ℂ))) =
        ∫ v in Ioi (1:ℝ), g v := by
    calc
      _ = ∫ u in Ioi (0:ℝ), Real.exp u • g (Real.exp u) := by
        apply integral_congr_ae
        refine ae_of_all _ fun u => ?_
        dsimp only [g]
        rw [Complex.real_smul, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)),
          ← Complex.ofReal_log (Real.exp_nonneg u), Real.log_exp, Complex.ofReal_exp,
          mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      _ = _ := by simpa only [Real.exp_zero] using integral_comp_exp_Ioi g 0
  apply (eq_div_iff hs₀).mpr
  rw [hsubst, mul_comm]
  exact hL.symm

private theorem correction_damped_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) (u : ℝ) :
    dirichletCorrection χ u * Complex.exp (-s * (u:ℂ)) =
      if χ = 1 then Complex.exp ((1-s)*(u:ℂ)) - Complex.exp (-s*(u:ℂ)) else 0 := by
  by_cases hχ : χ = 1
  · rw [dirichletCorrection, ite_eq_left hχ, ite_eq_left hχ, sub_mul, one_mul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    ring
  · rw [dirichletCorrection, ite_eq_right hχ, ite_eq_right hχ, zero_mul]

private theorem correction_damped_integral {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => dirichletCorrection χ u * Complex.exp (-s*(u:ℂ))) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), dirichletCorrection χ u * Complex.exp (-s*(u:ℂ))) =
        (if χ = 1 then (s-1)⁻¹ else 0) / s := by
  simp_rw [correction_damped_eq]
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ]
    have h₁ : (1-s).re < 0 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have h₂ : (-s).re < 0 := by simp only [Complex.neg_re]; linarith
    have hi₁ := integrableOn_exp_mul_complex_Ioi h₁ 0
    have hi₂ := integrableOn_exp_mul_complex_Ioi h₂ 0
    refine ⟨hi₁.sub hi₂, ?_⟩
    rw [integral_sub hi₁ hi₂, integral_exp_mul_complex_Ioi h₁ 0, integral_exp_mul_complex_Ioi h₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hs₀ : s ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hs
      linarith
    have hs₁ : s-1 ≠ 0 := by
      intro he
      have he' := sub_eq_zero.mp he
      rw [he', Complex.one_re] at hs
      linarith
    have hs₁' : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hs₁))
    field_simp [hs₀, hs₁, hs₁']
    ring
  · simp only [ite_eq_right hχ, integrableOn_zero, integral_zero, zero_div, and_self]

private theorem integral_dampedDirPath_split {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ u, damped (dirPath χ) s u) =
      (∫ u in Ioi (0:ℝ), dirichletPrefix χ (Real.exp u) * Complex.exp (-s*(u:ℂ))) -
      (∫ u in Ioi (0:ℝ), dirichletCorrection χ u * Complex.exp (-s*(u:ℂ))) := by
  let F := damped (dirPath χ) s
  let A (u : ℝ) := dirichletPrefix χ (Real.exp u) * Complex.exp (-s*(u:ℂ))
  let B (u : ℝ) := dirichletCorrection χ u * Complex.exp (-s*(u:ℂ))
  have hF (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : F u = A u - B u := by
    have hu₀ : 0 ≤ u := (show (0:ℝ) < u from hu).le
    simp only [F, damped, dirPath, ite_eq_left hu₀, A, B, sub_mul]
  have hI : (Ici (0:ℝ)).indicator F = F := by
    funext u
    by_cases hu : u ∈ Ici (0:ℝ)
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu, show F u = 0 from
        damped_dirPath_zero_of_neg χ s (lt_of_not_ge hu)]
  have hiF : IntegrableOn F (Ioi 0) := (damped_dirPath_integrable χ hs).integrableOn
  have hiB : IntegrableOn B (Ioi 0) := (correction_damped_integral χ hs).1
  have hiA : IntegrableOn A (Ioi 0) := (hiF.add hiB).congr_fun
    (fun u hu => by change F u + B u = A u; rw [hF u hu]; ring) measurableSet_Ioi
  calc
    _ = ∫ u in Ioi (0:ℝ), F u := by
      rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici, hI]
    _ = ∫ u in Ioi (0:ℝ), A u - B u :=
      setIntegral_congr_fun measurableSet_Ioi hF
    _ = _ := integral_sub hiA hiB

theorem integral_dampedDirPath {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ u, damped (dirPath χ) s u) = -logDeriv (AlpogeSuperZeta.regularDirichlet χ) s / s := by
  have hΛ : LSeries (dirichletCoeff χ) s = -logDeriv (DirichletCharacter.LFunction χ) s := by
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs, ← neg_div]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [integral_dampedDirPath_split χ hs, integral_dampedDirichletPrefix χ hs,
    (correction_damped_integral χ hs).2, hΛ,
    AlpogeSuperZeta.dirichlet_neg_logDeriv_eq_regular χ hs, ← sub_div]
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ, add_sub_cancel_right]
  · simp only [ite_eq_right hχ, add_zero, sub_zero]

/-- Exact Fourier transform on the half-plane of absolute convergence. -/
theorem fourier_dampedDirPath {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) :
    𝓕 (damped (dirPath χ) z) =
      line (fun s => -logDeriv (AlpogeSuperZeta.regularDirichlet χ) s / s) z := by
  funext t
  let s := z + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hs : 1 < s.re := by
    simpa only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hz
  rw [Real.fourier_real_eq_integral_exp_smul]
  change _ = -logDeriv (AlpogeSuperZeta.regularDirichlet χ) s / s
  rw [← integral_dampedDirPath χ hs]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [smul_eq_mul, damped]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  dsimp [s]
  push_cast
  ring

theorem dirPath_fourier_data {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {z : ℂ}
    (hz : 1 < z.re) :
    Integrable (damped (dirPath χ) z) ∧ MemLp (damped (dirPath χ) z) 2 volume ∧
      𝓕 (damped (dirPath χ) z) =
        line (fun s => -logDeriv (AlpogeSuperZeta.regularDirichlet χ) s / s) z :=
  ⟨damped_dirPath_integrable χ hz, damped_dirPath_memLp χ hz, fourier_dampedDirPath χ hz⟩

end
end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.integral_dampedDirichletPrefix
#print axioms CylinderBand.Mellin.integral_dampedDirPath
#print axioms CylinderBand.Mellin.fourier_dampedDirPath
#print axioms CylinderBand.Mellin.dirPath_fourier_data

-- Lean prints the mangled internal names for the private proofs.
 #print axioms CylinderBand.Mellin.dirichletCoeff_sum_norm_bigO
 #print axioms CylinderBand.Mellin.correction_damped_eq
 #print axioms CylinderBand.Mellin.correction_damped_integral
 #print axioms CylinderBand.Mellin.integral_dampedDirPath_split
