import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace FieldTarget

open scoped ComplexConjugate

/-- If two readings differ by a positive constant times a positive real
base raised to the input, a shared reflection at one nonzero off-center
real input determines both the base and the unit phase. -/
theorem reflectedMellin_base_and_phase_eq_one
    {F G : ℂ → ℂ} {C B x : ℝ} {ε : ℂ}
    (hC : 0 < C) (hB : 0 < B) (hx : x ≠ 1 / 2) (hε : ‖ε‖ = 1)
    (hF : F ((1 - x : ℝ) : ℂ) = conj (F (x : ℂ)))
    (hG : G ((1 - x : ℝ) : ℂ) = ε * conj (G (x : ℂ)))
    (hModel : ∀ t : ℝ, G (t : ℂ) = ((C * B ^ t : ℝ) : ℂ) * F (t : ℂ))
    (hFx : F (x : ℂ) ≠ 0) : B = 1 ∧ ε = 1 := by
  have hCoeff : ((C * B ^ (1 - x) : ℝ) : ℂ) = ε * ((C * B ^ x : ℝ) : ℂ) := by
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hFx)
    simpa only [hModel, hF, map_mul, Complex.conj_ofReal, mul_assoc] using hG
  have hNorm : C * B ^ (1 - x) = C * B ^ x := calc
    _ = ‖((C * B ^ (1 - x) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hB _))]
    _ = ‖ε * ((C * B ^ x : ℝ) : ℂ)‖ := congrArg (fun z : ℂ ↦ ‖z‖) hCoeff
    _ = _ := by
      rw [norm_mul, hε, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hB _))]
  have hPow := mul_left_cancel₀ hC.ne' hNorm
  have hLog := congrArg Real.log hPow
  rw [Real.log_rpow hB, Real.log_rpow hB] at hLog
  have hProd : (1 - 2 * x) * Real.log B = 0 := by linarith
  have hLogZero := (mul_eq_zero.mp hProd).resolve_left (fun h ↦ hx (by linarith))
  have hBase : B = 1 := by
    have hExp := congrArg Real.exp hLogZero
    rwa [Real.exp_log hB, Real.exp_zero] at hExp
  have hPhase : (1 : ℂ) * (C : ℂ) = ε * (C : ℂ) := by simpa [hBase] using hCoeff
  exact ⟨hBase, (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne') hPhase).symm⟩

#check @reflectedMellin_base_and_phase_eq_one
#print axioms reflectedMellin_base_and_phase_eq_one

end FieldTarget
