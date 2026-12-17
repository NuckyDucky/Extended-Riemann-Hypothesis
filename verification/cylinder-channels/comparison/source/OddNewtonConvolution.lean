import OddTaylorTrace
import OddLogDerivative

/-!
# Newton convolution for the measured spectrum

The Taylor coefficients of the measured resolvent satisfy the same
triangular recurrence as the rational, formal trace series.
The coefficient of the new unknown is the constant 1.
-/
namespace SuperZeta.Moments
open Spectrum UnitSpectrum Filter Topology Metric Finset
noncomputable section

theorem measured_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), (determinantCoeff 1 k:ℂ) * resolvent (n-k) 0 =
    -((determinantCoeff 1 (n+1):ℂ)*((n:ℂ)+1)) := by
  obtain ⟨r,hr⟩ := safe_exists
  have h : coupledDet * resolvent 0 =ᶠ[𝓝 0] -deriv coupledDet := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr.1] with z hz using determinant_resolvent hr hz
  have he := h.iteratedDeriv_eq n
  rw [iteratedDeriv_mul (coupledDet_analytic 0).contDiffAt resolvent_analytic.contDiffAt,
    iteratedDeriv_neg,← iteratedDeriv_succ',determinant_derivatives] at he
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  rw [mul_sum]
  calc
    _ = ∑ k ∈ range (n+1), (n.choose k:ℂ) * iteratedDeriv k coupledDet 0 *
        iteratedDeriv (n-k) (resolvent 0) 0 := by
      apply sum_congr rfl
      intro k hk
      rw [determinant_derivatives,(resolvent_iterated (n-k)).eq_of_nhds]
      exact (binomial_cancel (Nat.le_of_lt_succ (mem_range.mp hk)) _ _).symm
    _ = _ := by rw [he,Nat.factorial_succ]; push_cast; ring

theorem formal_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), (determinantCoeff 1 k:ℂ) * (traceCoeff 1 (n-k):ℂ) =
    -((determinantCoeff 1 (n+1):ℂ)*((n:ℂ)+1)) := by
  have h := congrArg (fun a : ℚ => (a:ℂ)) (newton_convolution 1 n)
  push_cast at h
  exact h

theorem trace_at_zero (n : ℕ) : resolvent n 0 = (traceCoeff 1 n:ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := (measured_convolution n).trans (formal_convolution n).symm
    rw [← sub_eq_zero,← sum_sub_distrib,sum_eq_single 0] at h
    · have h0 : determinantCoeff 1 0 = 1 := by norm_num [determinantCoeff,Nat.factorial]
      simpa [h0,sub_eq_zero] using h
    · intro k hk hk0
      have hk' := mem_range.mp hk
      rw [ih (n-k) (by omega),sub_self]
    · simp

theorem trace_moment (n : ℕ) :
    HasSum (fun j => (squaredRoot j)⁻¹^(n+1)) (traceCoeff 1 n:ℂ) := by
  obtain ⟨r,hr⟩ := safe_exists
  rw [← trace_at_zero]
  simpa only [resolvent,kernel,sub_zero] using
    (kernel_sum n hr (mem_ball_self hr.1)).hasSum

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.measured_convolution
#print axioms SuperZeta.Moments.formal_convolution
#print axioms SuperZeta.Moments.trace_at_zero
#print axioms SuperZeta.Moments.trace_moment
