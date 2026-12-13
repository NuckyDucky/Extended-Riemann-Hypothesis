import OddClosure
import OddIntegerAlgorithm

/-!
# A sufficient integer test for two endpoints

The complex spectrum is used once, in trace_error. Given m and the
two candidate fractions a/b, c/b, the remaining checks take place
over the integers. No root coordinates need to be supplied.
-/
namespace SuperZeta.Moments
open UnitSpectrum
noncomputable section

def denom (m : ℕ) : ℤ := (2*m).factorial * (9:ℤ)^m
def budget (m : ℕ) : ℤ := 4 * (4:ℤ)^m * (2*m).factorial

theorem trace_scaled {m : ℕ} (hm : 0 < m) :
    (entry m:ℝ) * 9^m = trace m * denom m := by
  have he := entry_eq (m-1)
  rw [Nat.sub_add_cancel hm] at he
  have h : (entry m:ℝ) = ((2*m).factorial:ℝ) * trace m := by
    have ht := congrArg (fun a : ℚ => (a:ℝ)) he
    push_cast at ht
    exact ht
  rw [h,denom]
  push_cast
  ring

theorem error_scaled (m : ℕ) :
    (budget m:ℝ) = cost m * denom m := by
  unfold budget cost denom
  push_cast
  rw [div_pow]
  field_simp

theorem certified_trace {m a b c : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hL : (a:ℤ)^(2*m) * (entry m * 9^m + budget m) < (b:ℤ)^(2*m) * denom m)
    (hU : (b:ℤ)^(2*m) * denom m < (c:ℤ)^(2*m) * (entry m * 9^m - budget m)) :
    a / (b:ℝ) < dottie ∧ dottie < c / (b:ℝ) := by
  have hd := dottie_spec.1.1
  have he : 0 < (denom m:ℝ) := by
    unfold denom
    push_cast
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  have h₁ : (a:ℝ)^(2*m) * ((entry m:ℝ)*9^m + (budget m:ℝ)) < (b:ℝ)^(2*m)*denom m := by
    exact_mod_cast hL
  have h₂ : (b:ℝ)^(2*m)*denom m < (c:ℝ)^(2*m)*((entry m:ℝ)*9^m - (budget m:ℝ)) := by
    exact_mod_cast hU
  rw [trace_scaled hm,error_scaled,← add_mul,← mul_assoc] at h₁
  rw [trace_scaled hm,error_scaled,← sub_mul,← mul_assoc] at h₂
  have h₃ := lt_of_mul_lt_mul_right h₁ he.le
  have h₄ := lt_of_mul_lt_mul_right h₂ he.le
  obtain ⟨ha,hc⟩ := abs_le.mp (trace_error hm)
  have hl : (a:ℝ)^(2*m) * (dottie^(2*m))⁻¹ < (b:ℝ)^(2*m) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [ha]) (by positivity)) h₃
  have hu : (b:ℝ)^(2*m) < (c:ℝ)^(2*m) * (dottie^(2*m))⁻¹ :=
    lt_of_lt_of_le h₄ (mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity))
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity),← mul_pow] at hl
  rw [← div_eq_mul_inv,lt_div_iff₀ (by positivity),← mul_pow] at hu
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm dottie]
  constructor
  · exact lt_of_not_ge fun h => hl.not_ge (pow_le_pow_left₀ (by positivity) h _)
  · exact lt_of_not_ge fun h => hu.not_ge (pow_le_pow_left₀ (by positivity) h _)

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.trace_scaled
#print axioms SuperZeta.Moments.error_scaled
#print axioms SuperZeta.Moments.certified_trace
