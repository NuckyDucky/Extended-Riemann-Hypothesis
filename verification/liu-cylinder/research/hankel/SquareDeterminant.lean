import LiuAreaCoefficients
import Mathlib.Analysis.Analytic.Order

/-! The field determinant from the companion Super Zeta interpolation experiment.
The construction uses the existing mixed-theta coefficients and paired convergence. -/
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology Complex FieldTarget FieldTarget.AreaReview FieldTarget.AreaReview.Scale StripCover
open scoped ENNReal
noncomputable section
variable (K : Type) [Field K] [NumberField K]

def D (x : ℂ) := ∑' j : ℕ, x^j * (coefficients K).coeff (2*j)
theorem sm (x : ℂ) : Summable (fun j : ℕ => x^j * (coefficients K).coeff (2*j)) := by
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have h := ((series_full K).hasSum (y := u) (by simp)).summable.comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from fun i j h => by dsimp at h; omega)
  simpa only [Function.comp_def,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,pow_mul] using h
theorem entireD : Differentiable ℂ (D K) := by
  intro x
  let R := ‖x‖+1
  have hx : x ∈ Metric.ball (0:ℂ) R := by simp [R]
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j : ℕ => fun w : ℂ => w^j * (coefficients K).coeff (2*j))
    (sm K (R:ℂ)).norm (fun i => by fun_prop) Metric.isOpen_ball ?_).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  intro i w hw
  simp only [Metric.mem_ball,dist_zero_right] at hw
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ R by unfold R; positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (norm_nonneg _)
theorem factorD : mixedThetaEntireReading K = fun z => D K ((z-1/2)^2) := by
  have hd : Differentiable ℂ (fun z : ℂ => D K ((z-1/2)^2)) :=
    (entireD K).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => (z-1/2)^2))
  apply ((mixedThetaEntireReading_differentiable K).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hd.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := (3/4:ℂ))
  have ho : IsOpen right := isOpen_Ioo.preimage continuous_re
  have hm : (3/4:ℂ) ∈ right := by norm_num [right, Set.mem_Ioo, Complex.div_re]
  filter_upwards [ho.mem_nhds hm] with z hz
  exact tendsto_nhds_unique ((paired_local K).tendsto_at hz) (sm K ((z-1/2)^2)).hasSum.tendsto_sum_nat
theorem slopeD (u : ℂ) :
    logDeriv (mixedThetaEntireReading K) (1/2+u) = 2*u*logDeriv (D K) (u^2) := by
  rw [factorD]
  have h := ((entireD K _).hasDerivAt.comp (1/2+u)
    (((hasDerivAt_id' (1/2+u)).sub_const (1/2:ℂ)).fun_pow 2))
  simp only [Function.comp_def] at h
  simp only [logDeriv_apply,h.deriv,add_sub_cancel_left]
  ring
#print axioms entireD
#print axioms factorD
#print axioms slopeD

theorem centerAux (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    analyticOrderAt (fun z : ℂ => f ((z-c)^2)) c = analyticOrderAt f 0 * 2 := by
  let g := fun z : ℂ => z-c
  have hg : AnalyticAt ℂ g c := analyticAt_id.sub analyticAt_const
  have hz : (g^2) c = 0 := by simp [g]
  have hh : AnalyticAt ℂ f ((g^2) c) := hz.symm ▸ hf
  change analyticOrderAt (f ∘ (g^2)) c = _
  rw [hh.analyticOrderAt_comp (hg.pow 2), hz]
  have he : (fun z => (g^2) z - (0:ℂ)) = (g^2) := by funext z; rw [sub_zero]
  rw [he, analyticOrderAt_pow hg]
  have hu : analyticOrderAt g c = 1 := analyticOrderAt_id_sub_const_self
  rw [hu,two_smul,one_add_one_eq_two]
theorem centerD : analyticOrderAt (mixedThetaEntireReading K) (1/2) =
    analyticOrderAt (D K) 0 * 2 := by
  rw [factorD]
  exact centerAux (D K) ((entireD K).differentiableOn.analyticOnNhd isOpen_univ 0 (Set.mem_univ _)) _
theorem awayD (z : ℂ) (hz : z ≠ 1/2) :
    analyticOrderAt (mixedThetaEntireReading K) z = analyticOrderAt (D K) ((z-1/2)^2) := by
  rw [factorD]
  let g := fun z : ℂ => z-1/2
  have hg : AnalyticAt ℂ g z := analyticAt_id.sub analyticAt_const
  apply analyticOrderAt_comp_of_deriv_ne_zero (f := D K) (hg.pow 2)
  change deriv (fun w : ℂ => (w-1/2)^2) z ≠ 0
  rw [(((hasDerivAt_id' z).sub_const (1/2:ℂ)).fun_pow 2).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz)
#print axioms centerD
#print axioms awayD

end
end FieldTarget.NewtonReview.SquareTest
