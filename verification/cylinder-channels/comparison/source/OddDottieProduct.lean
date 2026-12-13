import OddGridEquality
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Dottie number as a product over the nonreal levels

The real root contributes -2 log d to the derivative at zero. Each
conjugate pair after subtraction of its integer reference contributes
twice the real logarithm of the ratio below.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds OddScale
open scoped ComplexConjugate
noncomputable section

def dottieFactor (n : ℕ) : ℝ :=
  endpoint n ^ 2 / ((x (levelHeight n))^2 + (levelHeight n)^2)

theorem dottieFactor_pos (n : ℕ) : 0 < dottieFactor n := by
  have ht := (levelHeight_spec n).1
  unfold dottieFactor endpoint
  positivity

private theorem power_deriv {z : ℂ} (h : z ≠ 0) :
    HasDerivAt (fun s : ℂ => z ^ (-s)) (-Complex.log z) 0 := by
  simpa using (hasDerivAt_id' (0:ℂ)).neg.const_cpow (c:=z) (.inl h)

theorem integer_derivative_re (n : ℕ) :
    (deriv (integerResidual n) 0).re = 2*Real.log (dottieFactor n) := by
  have hg : 0 < endpoint n^2 := by unfold endpoint; positivity
  have hn : node n ≠ 0 := root_ne_zero (.inr (.inl n))
  have hc : conj (node n) ≠ 0 := (map_ne_zero _).mpr hn
  have he : grid n ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have h : HasDerivAt (integerResidual n)
      (-Complex.log (node n) + -Complex.log (conj (node n)) - 2 * (-Complex.log (grid n))) 0 :=
    ((power_deriv hn).add (power_deriv hc)).sub ((power_deriv he).const_mul 2)
  have hu : ‖node n‖ = (x (levelHeight n))^2 + (levelHeight n)^2 := by
    rw [node,norm_pow,Complex.sq_norm,Complex.normSq_apply]
    simp [u,pow_two]
  have ht := (levelHeight_spec n).1
  rw [h.deriv, dottieFactor,Real.log_div hg.ne' (by positivity)]
  simp only [two_mul,Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.log_re,
    Complex.norm_conj,hu,grid,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  ring

theorem derivative_sum :
    HasSum (fun n => deriv (integerResidual n) 0) (Complex.log ((dottie^2:ℝ):ℂ)) := by
  obtain ⟨ha,hs⟩ := sum_grid_diff (by norm_num : -(1/2) < (0:ℂ).re)
  have hr : HasDerivAt realTerm (-Complex.log ((dottie^2:ℝ):ℂ)) 0 :=
    power_deriv (root_ne_zero (.inl ()))
  have he := (hr.add ha.differentiableAt.hasDerivAt).unique grid_deriv_zero
  rw [show deriv (fun z => ∑' n, integerResidual n z) 0 =
      Complex.log ((dottie^2:ℝ):ℂ) from by linear_combination he] at hs
  exact hs

theorem log_dottie :
    HasSum (fun n => Real.log (dottieFactor n)) (Real.log dottie) := by
  have ht := (Complex.hasSum_re derivative_sum).mul_left (1/2:ℝ)
  simp only [integer_derivative_re,Complex.log_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg dottie),Real.log_pow,Nat.cast_ofNat] at ht
  convert ht using 1
  · funext n
    ring
  · ring

theorem hasProd_dottie : HasProd dottieFactor dottie := by
  simpa only [Real.exp_log dottie_spec.1.1] using
    Real.hasProd_of_hasSum_log dottieFactor_pos log_dottie

theorem dottie_product :
    (∏' n : ℕ, (Real.pi*((n:ℝ)+1))^2 /
      ((x (levelHeight n))^2 + (levelHeight n)^2)) = dottie :=
  hasProd_dottie.tprod_eq

theorem product_fixed_point :
    (∏' n, dottieFactor n) = Real.cos (∏' n, dottieFactor n) := by
  rw [hasProd_dottie.tprod_eq]
  exact dottie_spec.2

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.dottieFactor_pos
#print axioms SuperZeta.RelativeSeries.integer_derivative_re
#print axioms SuperZeta.RelativeSeries.derivative_sum
#print axioms SuperZeta.RelativeSeries.log_dottie
#print axioms SuperZeta.RelativeSeries.hasProd_dottie
#print axioms SuperZeta.RelativeSeries.dottie_product
#print axioms SuperZeta.RelativeSeries.product_fixed_point
