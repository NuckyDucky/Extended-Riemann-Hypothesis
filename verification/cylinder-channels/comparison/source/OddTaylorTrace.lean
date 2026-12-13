import OddConvergence
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor coefficients of the cosine determinant

The power series used to construct the determinant has infinite radius.
Uniqueness identifies its coefficients with the normalized derivatives.
-/
namespace SuperZeta.Moments
open Spectrum
noncomputable section

theorem determinant_derivatives (n : ℕ) :
    iteratedDeriv n coupledDet 0 = (n.factorial:ℂ) * (determinantCoeff 1 n:ℂ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (determinantCoeff 1 k:ℂ))
  have hrad : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    let v := (↑(Real.sqrt r):ℂ)
    have hv : v^2=((r:ℝ):ℂ) := by
      change (↑(Real.sqrt r):ℂ)^2=_
      rw [← Complex.ofReal_pow, Real.sq_sqrt r.coe_nonneg]
    have h := (determinant_hasSum 1 v).summable.norm
    simp only [hv, norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg] at h
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using h
  have hp : HasFPowerSeriesAt coupledDet p 0 :=
    (p.hasFPowerSeriesOnBall (by simp [hrad])).hasFPowerSeriesAt
  have he := (coupledDet_analytic 0).hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have h := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he) n
  rw [div_eq_iff (by exact_mod_cast (Nat.factorial_ne_zero n)),mul_comm] at h
  exact h

theorem binomial_cancel {n k : ℕ} (hk : k ≤ n) (a b : ℂ) :
    (n.choose k : ℂ) * ((k.factorial:ℂ) * a) * (((n-k).factorial:ℂ) * b) =
    (n.factorial:ℂ)*(a*b) := by
  have he : (n.choose k:ℂ) * (k.factorial:ℂ) * ((n-k).factorial:ℂ) = (n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [← he]
  ring

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.determinant_derivatives
#print axioms SuperZeta.Moments.binomial_cancel
