import GaussianPrefixGrowth
import Discriminant23InnerMotion

namespace FieldTarget
open ERH.ExternalResearch
open scoped ArithmeticFunction.vonMangoldt Classical
noncomputable section

theorem innerCycle_zero : innerCycleCoeff 0=0 := by
  simp [innerCycleCoeff]

theorem innerCycle_linear (n : ℕ) : |innerCycleCoeff n|≤2*(n:ℝ) := by
  exact (innerCycleCoeff_bound n).trans
    (mul_le_mul_of_nonneg_left
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))) (by norm_num))

theorem classFold_ne_zero_of_innerDyadicUpper
    (hQ : ∀ ε : ℝ, 0<ε → ∃ C≥(0:ℝ), ∀ u≥(0:ℝ),
      |logGaussian innerCorrectionCoeff u|≤C*Real.exp (ε*u))
    (h : SquareRootDyadicUpper innerCycleCoeff)
    {w : ℂ} (hlo : 1/2<w.re) (hhi : w.re<1) :
    discriminant23CharacterFold w ≠ 0 :=
  classFold_ne_zero_of_innerCycleArea hQ
    (gaussian_area_of_dyadic_upper innerCycle_zero innerCycle_linear innerCycle_summable h)
    hlo hhi

end
end FieldTarget

#print axioms FieldTarget.innerCycle_zero
#print axioms FieldTarget.innerCycle_linear
#print axioms FieldTarget.classFold_ne_zero_of_innerDyadicUpper
