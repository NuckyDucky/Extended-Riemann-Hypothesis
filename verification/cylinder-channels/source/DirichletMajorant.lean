import MellinDefs
import GaussianDirichletVerticalGrowth

namespace CylinderBand.Mellin

open AlpogeSuperZeta MeasureTheory Set
noncomputable section

/-- Regularized Dirichlet logarithmic derivative in the prefix Mellin transform. -/
def dirG {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  -logDeriv (regularDirichlet χ) z / z

theorem dirG_differentiable (hDir : DirichletLZerosOnLine)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ℝ} (ha : 1/2 < a) :
    DifferentiableOn ℂ (dirG χ) {z | a < z.re ∧ z.re < 3} := by
  intro z hz
  have hhalf : 1/2 < z.re := ha.trans hz.1
  have hn : z ≠ 0 := by
    intro h
    subst z
    norm_num at hhalf
  have h := (regularDirichlet_differentiable χ).analyticAt z
  exact (((h.deriv.div h (regularDirichlet_ne_zero hDir χ hhalf)).neg.div
    analyticAt_id hn).differentiableAt.differentiableWithinAt)

theorem power_majorant_memLp (C : ℝ) :
    MemLp (fun t : ℝ => C * (1 + |t|)^(-3/4 : ℝ)) 2 volume := by
  have hbase : Continuous (fun t : ℝ => 1 + |t|) := by fun_prop
  have hcont : Continuous (fun t : ℝ => C * (1+|t|)^(-3/4 : ℝ)) :=
    continuous_const.mul (hbase.rpow_const
      (fun t => Or.inl (ne_of_gt (show 0 < 1 + |t| by positivity))))
  apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(3/2 : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3/2)
  have he (t : ℝ) : (C * (1+|t|)^(-3/4 : ℝ))^2 =
      C^2 * (1 + ‖t‖)^(-(3/2 : ℝ)) := by
    have hnon : 0 ≤ 1+|t| := by positivity
    rw [mul_pow, Real.norm_eq_abs, ← Real.rpow_mul_natCast hnon (-3/4 : ℝ) 2]
    congr 2
    norm_num
  simpa only [he] using hi.const_mul (C^2)

theorem log_le_quarter_power {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 5 * x^(1/4 : ℝ) := by
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hx) (by norm_num : (0:ℝ) < 1/4)
  have hpow : 1 ≤ x^(1/4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith only [hlog, hpow]

theorem line_quotient_majorant (f : ℂ → ℂ) {a C : ℝ} (ha : 1/2 < a) (hC : 0 ≤ C)
    (hf : ∀ w : ℂ, a < w.re → w.re < 3 →
      ‖f w‖ ≤ C * (1 + Real.log (1+|w.im|))) :
    ∃ B : ℝ → ℝ, MemLp B 2 volume ∧ ∀ z ∈ strip a, ∀ t : ℝ,
      ‖line (fun w => f w / w) z t‖ ≤ B t := by
  let A := 2 + 2 * Real.pi
  refine ⟨fun t => (25*C*A) * (1 + |t|)^(-3/4 : ℝ), power_majorant_memLp _, ?_⟩
  intro z hz t
  let w := z + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hre : w.re = z.re := by simp [w, Complex.mul_re]
  have him : w.im = z.im + 2 * Real.pi * t := by simp [w, Complex.mul_im]
  have hz₁ : a < z.re := hz.1
  have hz₂ : z.re < 3 := hz.2.1
  have hz₃ : |z.im| < 1 := hz.2.2
  have hhalf : 1/2 < ‖w‖ := by rw [← hre] at hz₁; linarith only [ha, hz₁, Complex.re_le_norm w]
  have hW : 0 < ‖w‖ := by linarith only [hhalf]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hpi]
  have hmul : |2 * Real.pi * t| = (2 * Real.pi) * |t| := by rw [abs_mul, abs_of_nonneg hpi]
  have himUpper : |w.im| ≤ |z.im| + (2 * Real.pi) * |t| := by
    rw [him, ← hmul]
    exact abs_add_le _ _
  have himLower : (2 * Real.pi) * |t| ≤ |w.im| + |z.im| := by
    rw [← hmul, show 2*Real.pi*t = w.im - z.im by rw [him]; ring, sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le w.im (-z.im)
  let T := 1 + |t|
  have hT : 0 < T := by dsimp only [T]; positivity
  have hden : T ≤ 5 * ‖w‖ := by
    have hcoef : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have ht := mul_le_mul_of_nonneg_right hcoef (abs_nonneg t)
    dsimp only [T]
    linarith only [ht, himLower, Complex.abs_im_le_norm w, hz₃, hhalf]
  have harg : 1+|w.im| ≤ A*T := by
    dsimp only [A,T]
    nlinarith only [himUpper, hz₃, hpi, abs_nonneg t, mul_nonneg hpi (abs_nonneg t)]
  have hscale : A^(1/4 : ℝ) ≤ A := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1/4 : ℝ) ≤ 1))
  have hnumer : ‖f w‖ ≤ (5*C*A) * T^(1/4 : ℝ) := by
    calc
      _ ≤ C * (1 + Real.log (1+|w.im|)) := hf w (hre ▸ hz₁) (hre ▸ hz₂)
      _ ≤ C * (5 * (1+|w.im|)^(1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_le_quarter_power (le_add_of_nonneg_right (abs_nonneg _))) hC
      _ ≤ C * (5 * (A*T)^(1/4 : ℝ)) := by
        gcongr
      _ ≤ C * (5 * (A * T^(1/4 : ℝ))) := by
        rw [Real.mul_rpow (zero_le_one.trans hA) hT.le]
        gcongr
      _ = _ := by ring
  have hratio : T^(1/4 : ℝ) / T = T^(-3/4 : ℝ) := by
    calc
      _ = T^(1/4 : ℝ) / T^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hT]; norm_num
  change ‖f w / w‖ ≤ _
  rw [norm_div]
  calc
    _ ≤ ((5*C*A) * T^(1/4 : ℝ)) / ‖w‖ := div_le_div_of_nonneg_right hnumer hW.le
    _ ≤ ((5*C*A) * T^(1/4 : ℝ)) / (T/5) := by
      apply div_le_div_of_nonneg_left
      · positivity
      · positivity
      · linarith only [hden]
    _ = _ := by
      change ((5*C*A) * T^(1/4 : ℝ)) / (T/5) = (25*C*A)*T^(-3/4 : ℝ)
      rw [← hratio, div_div_eq_mul_div]
      ring

theorem dirG_majorant (hDir : DirichletLZerosOnLine)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ℝ} (ha : 1/2 < a) (ha₁ : a ≤ 1) :
    ∃ B : ℝ → ℝ, MemLp B 2 volume ∧ ∀ z ∈ strip a, ∀ t : ℝ,
      ‖line (dirG χ) z t‖ ≤ B t := by
  obtain ⟨C, hC, h⟩ := rationalDirichlet_logDeriv_critical_strip hDir N ha ha₁
  apply line_quotient_majorant (fun w => -logDeriv (regularDirichlet χ) w) ha hC.le
  intro w hw₁ hw₂
  rw [norm_neg]
  exact h χ w hw₁.le (by linarith only [hw₂, ha₁])

end
end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.dirG_differentiable
#print axioms CylinderBand.Mellin.power_majorant_memLp
#print axioms CylinderBand.Mellin.log_le_quarter_power
#print axioms CylinderBand.Mellin.line_quotient_majorant
#print axioms CylinderBand.Mellin.dirG_majorant
