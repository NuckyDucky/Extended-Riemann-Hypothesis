import CylinderSmoothingBound

namespace CylinderSmoothing

noncomputable section

def higherHeatMultiplier (m : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma s * (1 - (2 : ℂ)^(-s))^m

theorem higherHeatMultiplier_ne_zero {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    higherHeatMultiplier m s ≠ 0 := by
  have hf : 1 - (2 : ℂ)^(-s) ≠ 0 := by
    intro hz
    exact heat_multiplier_ne_zero hs (by rw [hz, mul_zero])
  exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs) (pow_ne_zero _ hf)

theorem higherHeatMultiplier_succ_analyticAt {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    AnalyticAt ℂ (higherHeatMultiplier (m + 1)) s := by
  have hp : Differentiable ℂ (fun z : ℂ => (2 : ℂ)^(-z)) :=
    differentiable_neg.const_cpow (Or.inl (by norm_num))
  have hf : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ)^(-z)) s :=
    analyticAt_const.sub (hp.analyticAt s)
  have he : higherHeatMultiplier (m + 1) =
      (fun z : ℂ => Complex.Gamma z * (1 - (2 : ℂ)^(-z))) *
        (fun z : ℂ => 1 - (2 : ℂ)^(-z)) ^ m := by
    funext z
    change Complex.Gamma z * (1 - (2 : ℂ)^(-z))^(m + 1) =
      (Complex.Gamma z * (1 - (2 : ℂ)^(-z))) * (1 - (2 : ℂ)^(-z))^m
    rw [pow_succ]
    ring
  rw [he]
  exact (heat_multiplier_analyticAt hs).mul (hf.pow m)

end
end CylinderSmoothing

#print axioms CylinderSmoothing.higherHeatMultiplier_ne_zero
#print axioms CylinderSmoothing.higherHeatMultiplier_succ_analyticAt
