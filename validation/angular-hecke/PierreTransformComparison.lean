import GaussianAngularNormGrouping
import QuarticDualLine

open scoped BigOperators
namespace GaussianAngular73.DottieOrbit.DepthSix.Mellin

/-- A common external contribution survives regrouping exactly. -/
theorem pierre_weight_comparison (W V : ℕ → ℂ) (B E : ℂ)
    (hW : Summable fun n : ℕ => (n:ℝ)^3 * ‖W n‖)
    (hV : Summable fun n : ℕ => (n:ℝ)^3 * ‖V n‖) :
    ((∑' x, weightedRepresentative W x) =
      B * star (∑' x, weightedRepresentative V x) + E) ↔
    ((∑' n : ℕ, (n:ℂ)^2 * angularCoefficient n * W n) =
      B * star (∑' n : ℕ, (n:ℂ)^2 * angularCoefficient n * V n) + E) := by
  rw [(marked_grouping hW).2, (marked_grouping hV).2]

end GaussianAngular73.DottieOrbit.DepthSix.Mellin

namespace QuarticDualLine
/-- Any multiplier of the finite arithmetic transform samples only its supported line. -/
theorem quartic_weighted_frequency (e : AddChar (ZMod D) ℂ) (he : e.IsPrimitive)
    (K : ZMod D → ZMod D → ℂ) :
    (∑ h : ZMod D, ∑ k : ZMod D, K h k *
      (∑ b : ZMod D, ∑ a : ZMod D, signValue (a+R*b) * e (h*a+k*b))) =
    ∑ h : ZMod D, K h (R*h) * ((∑ u : ZMod D, signValue u * e (h*u)) * (D:ℂ)) := by
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (R*h)]
  · rw [fourier_line signValue e he, if_pos rfl]
  · intro k _ hk
    rw [fourier_line signValue e he, if_neg hk, mul_zero, mul_zero]
  · simp

end QuarticDualLine
#print axioms QuarticDualLine.quartic_weighted_frequency
#print axioms GaussianAngular73.DottieOrbit.DepthSix.Mellin.pierre_weight_comparison
