import MellinDefs

namespace CylinderBand.Mellin
open MeasureTheory Set Filter Finset
open scoped Classical
noncomputable section

/-- The Dirichlet von Mangoldt coefficient before the logarithmic cutoff. -/
def dirichletCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

/-- The finite prime-power prefix on the ordinary scale. -/
def dirichletPrefix {N : ℕ} (χ : DirichletCharacter ℂ N) (v : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, dirichletCoeff χ n

def dirichletCorrection {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  if χ = 1 then (Real.exp u : ℂ) - 1 else 0

/-- The pole-subtracted Dirichlet prefix on the logarithmic scale. -/
def dirPath {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  if 0 ≤ u then dirichletPrefix χ (Real.exp u) - dirichletCorrection χ u else 0

theorem dirichletPrefix_measurable {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Measurable (dirichletPrefix χ) :=
  (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, dirichletCoeff χ n)).comp
    Nat.measurable_floor

theorem dirichletCorrection_measurable {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Measurable (dirichletCorrection χ) := by
  change Measurable (fun u => dirichletCorrection χ u)
  by_cases hχ : χ = 1
  · simp only [dirichletCorrection, ite_eq_left hχ]
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).measurable.sub measurable_const
  · simp only [dirichletCorrection, ite_eq_right hχ]
    exact measurable_const

theorem dirPath_measurable {N : ℕ} (χ : DirichletCharacter ℂ N) : Measurable (dirPath χ) :=
  Measurable.ite measurableSet_Ici
    (((dirichletPrefix_measurable χ).comp Real.continuous_exp.measurable).sub
      (dirichletCorrection_measurable χ)) measurable_const

theorem dirichletCoeff_norm_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖dirichletCoeff χ n‖ ≤ Real.log n := by
  rw [dirichletCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

theorem dirichletPrefix_normSum_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {v : ℝ} (hv : 1 ≤ v) :
    (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, ‖dirichletCoeff χ n‖) ≤ v * Real.log v := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊v⌋₊, Real.log v := by
      refine sum_le_sum fun n hn => (dirichletCoeff_norm_le χ n).trans ?_
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
      have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn₁)
      exact Real.log_le_log hpos ((Nat.cast_le.mpr hn₂).trans (Nat.floor_le (zero_le_one.trans hv)))
    _ = (⌊v⌋₊ : ℝ) * Real.log v := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hv)) (Real.log_nonneg hv)

theorem dirichletPrefix_norm_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {v : ℝ} (hv : 1 ≤ v) :
    ‖dirichletPrefix χ v‖ ≤ v * Real.log v :=
  (norm_sum_le _ _).trans (dirichletPrefix_normSum_le χ hv)

theorem dirichletCorrection_norm_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {u : ℝ} (hu : 0 ≤ u) : ‖dirichletCorrection χ u‖ ≤ Real.exp u := by
  unfold dirichletCorrection
  split
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))]
    linarith
  · exact norm_zero.trans_le (Real.exp_nonneg _)

theorem dirPath_norm_le {N : ℕ} (χ : DirichletCharacter ℂ N) {u : ℝ} (hu : 0 ≤ u) :
    ‖dirPath χ u‖ ≤ (u+1)*Real.exp u := by
  rw [dirPath, ite_eq_left hu]
  have hp := dirichletPrefix_norm_le χ (Real.one_le_exp hu)
  rw [Real.log_exp] at hp
  exact (norm_sub_le _ _).trans ((add_le_add hp (dirichletCorrection_norm_le χ hu)).trans_eq (by ring))

theorem dirPath_norm_le_on_Icc {N : ℕ} (χ : DirichletCharacter ℂ N)
    {u b : ℝ} (hu : u ∈ Icc 0 b) :
    ‖dirPath χ u‖ ≤ (b+1)*Real.exp b :=
  (dirPath_norm_le χ hu.1).trans
    (mul_le_mul (by linarith only [hu.2]) (Real.exp_le_exp.mpr hu.2)
      (Real.exp_nonneg _) (by linarith [hu.1, hu.2]))

theorem damped_dirPath_measurable {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    Measurable (damped (dirPath χ) z) := by
  unfold damped
  exact (dirPath_measurable χ).mul (by fun_prop)

theorem damped_dirPath_zero_of_neg {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ)
    {u : ℝ} (hu : u < 0) : damped (dirPath χ) z u = 0 := by
  simp only [damped, dirPath, ite_eq_right (not_le.mpr hu), zero_mul]

private theorem integrable_of_exp_bound {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume) {k c : ℝ} (hc : c < 0)
    (hzero : ∀ u < 0, f u = 0) (hbound : ∀ u ≥ 0, ‖f u‖ ≤ k * Real.exp (c*u)) :
    Integrable f := by
  have hG : IntegrableOn (fun u => k * Real.exp (c*u)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr ((integrableOn_exp_mul_Ioi hc 0).const_mul k)
  refine (hG.integrable_indicator measurableSet_Ici).mono' hf (ae_of_all _ fun u => ?_)
  by_cases hu : 0 ≤ u
  · rw [Set.indicator_of_mem (show u ∈ Ici (0:ℝ) from hu)]
    exact hbound u hu
  · rw [Set.indicator_of_notMem (show u ∉ Ici (0:ℝ) from hu), hzero u (lt_of_not_ge hu), norm_zero]

private theorem damped_dirPath_bound {N : ℕ} (χ : DirichletCharacter ℂ N) {z : ℂ}
    (hz : 1 < z.re) :
    ∃ k > 0, ∃ c < 0, ∀ u ≥ 0, ‖damped (dirPath χ) z u‖ ≤ k * Real.exp (c*u) := by
  let ε := (z.re-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨1+ε⁻¹, by positivity, -ε, by linarith, fun u hu => ?_⟩
  have hu₁ : u ≤ ε⁻¹ * Real.exp (ε*u) := by
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    linarith only [Real.add_one_le_exp (ε*u)]
  have hu₂ : 1 ≤ Real.exp (ε*u) := Real.one_le_exp (mul_nonneg hε.le hu)
  have hu₃ : u+1 ≤ (1+ε⁻¹)*Real.exp (ε*u) := by linarith only [hu₁, hu₂]
  rw [damped, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ ((u+1)*Real.exp u) * Real.exp (-z.re*u) :=
      mul_le_mul_of_nonneg_right (dirPath_norm_le χ hu) (Real.exp_nonneg _)
    _ ≤ (((1+ε⁻¹)*Real.exp (ε*u))*Real.exp u)*Real.exp (-z.re*u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu₃ (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      dsimp [ε]
      ring

theorem damped_dirPath_integrable {N : ℕ} (χ : DirichletCharacter ℂ N) {z : ℂ}
    (hz : 1 < z.re) : Integrable (damped (dirPath χ) z) := by
  obtain ⟨k, _, c, hc, h⟩ := damped_dirPath_bound χ hz
  exact integrable_of_exp_bound (damped_dirPath_measurable χ z).aestronglyMeasurable hc
    (fun u hu => damped_dirPath_zero_of_neg χ z hu) h

theorem damped_dirPath_memLp {N : ℕ} (χ : DirichletCharacter ℂ N) {z : ℂ}
    (hz : 1 < z.re) : MemLp (damped (dirPath χ) z) 2 volume := by
  obtain ⟨k, _, c, hc, h⟩ := damped_dirPath_bound χ hz
  have hm := damped_dirPath_measurable χ z
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply integrable_of_exp_bound ((hm.norm).pow_const (2:ℕ)).aestronglyMeasurable
    (show 2*c < 0 by linarith)
  · intro u hu
    simp only [damped_dirPath_zero_of_neg χ z hu, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  · intro u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2).trans_eq ?_
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring

end
end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.dirichletPrefix_measurable
#print axioms CylinderBand.Mellin.dirichletCorrection_measurable
#print axioms CylinderBand.Mellin.dirPath_measurable
#print axioms CylinderBand.Mellin.dirichletCoeff_norm_le
#print axioms CylinderBand.Mellin.dirichletPrefix_normSum_le
#print axioms CylinderBand.Mellin.dirichletPrefix_norm_le
#print axioms CylinderBand.Mellin.dirichletCorrection_norm_le
#print axioms CylinderBand.Mellin.dirPath_norm_le
#print axioms CylinderBand.Mellin.dirPath_norm_le_on_Icc
#print axioms CylinderBand.Mellin.damped_dirPath_measurable
#print axioms CylinderBand.Mellin.damped_dirPath_zero_of_neg
#print axioms CylinderBand.Mellin.damped_dirPath_integrable
#print axioms CylinderBand.Mellin.damped_dirPath_memLp

-- Lean prints the mangled internal names for the private proofs.
 #print axioms CylinderBand.Mellin.integrable_of_exp_bound
 #print axioms CylinderBand.Mellin.damped_dirPath_bound
