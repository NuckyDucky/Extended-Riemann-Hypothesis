import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! Absolute convergence at two real numbers gives a bound throughout a
fixed strip. The maximum principle then replaces that bound by the actual
edge bounds, with no uniform estimate in the width of the strip assumed. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Set Filter Topology Complex MeasureTheory Asymptotics

theorem mellin_strip (P : WeakFEPair ℂ) (a b : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖P.Λ₀ z‖ ≤ C := by
  let f (s : ℂ) (t : ℝ) := (t:ℂ)^(s-1) • P.f_modif t
  have hi (s : ℂ) : IntegrableOn (f s) (Ioi (0:ℝ)) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  let g (t : ℝ) := ‖f a t‖ + ‖f b t‖
  have hg : IntegrableOn g (Ioi (0:ℝ)) := (hi a).norm.add (hi b).norm
  refine ⟨∫ t in Ioi (0:ℝ), g t,?_⟩
  intro z ha hb
  change ‖∫ t in Ioi (0:ℝ), f z t‖ ≤ _
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold g f
  simp only [norm_smul,norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re,ofReal_re]
  rcases le_total t 1 with h | h
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right ha 1)) (norm_nonneg _))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hb 1)) (norm_nonneg _))

theorem edge_max (P : WeakFEPair ℂ) {a b C : ℝ} (hab : a < b)
    (left : ∀ z : ℂ, z.re = a → ‖P.Λ₀ z‖ ≤ C)
    (right : ∀ z : ℂ, z.re = b → ‖P.Λ₀ z‖ ≤ C)
    (z : ℂ) (ha : a ≤ z.re) (hb : z.re ≤ b) : ‖P.Λ₀ z‖ ≤ C := by
  obtain ⟨M,hM⟩ := mellin_strip P a b
  refine PhragmenLindelof.vertical_strip P.differentiable_Λ₀.diffContOnCl
    ⟨0,div_pos Real.pi_pos (sub_pos.mpr hab),0,?_⟩ left right ha hb
  apply Asymptotics.IsBigO.of_bound M
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall fun w hw => by simpa using hM w hw.1.le hw.2.le

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.edge_max
