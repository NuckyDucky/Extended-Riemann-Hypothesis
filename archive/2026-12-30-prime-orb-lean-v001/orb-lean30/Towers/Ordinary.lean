import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace OrbTowers30.Ordinary
open PowerSeries
abbrev QP := Polynomial ℚ
noncomputable def evOne := Polynomial.evalRingHom (1:ℚ)
def ordinaryTau (i : ℕ) : ℚ := if i<2 then 0 else 2^(i-1)

/-- The specialized exponential generating series, independently of the ratio. -/
noncomputable def ordinarySeries : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ordinaryTau n / (n.factorial:ℚ))

theorem ordinary_formula :
    2 * ordinarySeries = rescale (2:ℚ) (exp ℚ) - 1 - 2 * X := by
  apply PowerSeries.ext
  intro n
  rw [two_mul,two_mul,map_add,map_sub,map_sub,map_add,coeff_rescale,coeff_exp,coeff_one,coeff_X]
  unfold ordinarySeries
  rw [coeff_mk]
  by_cases hn : n < 2
  · interval_cases n <;> norm_num [ordinaryTau]
  · rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1)]
    unfold ordinaryTau
    rw [ite_eq_right hn,Algebra.algebraMap_self_apply,
      show (2:ℚ)^n = 2^(n-1) * 2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    ring

theorem ordinary_ode :
    2 * ((1+X+ordinarySeries)*derivative ordinarySeries) =
      rescale (4:ℚ) (exp ℚ) - 1 := by
  have h := ordinary_formula
  have h2 : exp ℚ ^ 2 = rescale (2:ℚ) (exp ℚ) := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A:=ℚ) 2)
  have h4 : exp ℚ ^ 4 = rescale (4:ℚ) (exp ℚ) := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A:=ℚ) 4)
  rw [← h2] at h
  rw [← h4]
  have dh := congrArg (derivative (R := ℚ)) h
  simp only [two_mul,pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    derivative_exp,derivative_X,derivative_one] at dh
  have hd : derivative ordinarySeries = exp ℚ ^ 2 - 1 := by
    apply mul_left_cancel₀ (show (2:ℚ⟦X⟧) ≠ 0 by
      intro hz
      have h0 := congrArg constantCoeff hz
      rw [map_ofNat,map_zero] at h0
      norm_num at h0)
    linear_combination dh
  rw [hd]
  linear_combination (exp ℚ ^ 2 - 1) * h

#print axioms ordinary_formula
#print axioms ordinary_ode

theorem specialization_egf {τ : ℕ → QP} (h : (fun i => evOne (τ i)) = ordinaryTau) :
    PowerSeries.map evOne
      (PowerSeries.mk (fun n => Polynomial.C (1 / (n.factorial:ℚ)) * τ n)) = ordinarySeries := by
  have ht := h
  apply PowerSeries.ext
  intro n
  unfold ordinarySeries
  rw [coeff_map,coeff_mk,coeff_mk,map_mul]
  have he : evOne (τ n) = ordinaryTau n := congrFun ht n
  rw [he]
  have hv (x : ℚ) : evOne (Polynomial.C x) = x := by simp [evOne]
  rw [hv]
  ring

#print axioms specialization_egf

/-- In the ordinary tower the power-series argument is 2z−exp(2z)+1.
The fold substitution a=2 makes the exponential argument −2T. -/
theorem ordinary_argument {τ : ℕ → QP} (h : (fun i => evOne (τ i)) = ordinaryTau) :
    let t := PowerSeries.map evOne
       (PowerSeries.mk (fun n => Polynomial.C (1 / (n.factorial:ℚ)) * τ n));
    -(1 - (exp ℚ).subst (-(2 * t))) =
      (exp ℚ).subst (2 * X - rescale (2:ℚ) (exp ℚ) + 1) - 1 := by
  dsimp only
  rw [specialization_egf h,ordinary_formula]
  rw [show -(rescale (2:ℚ) (exp ℚ) - 1 - 2 * X) =
      2 * X - rescale (2:ℚ) (exp ℚ) + 1 by ring,neg_sub]

#print axioms ordinary_argument

end OrbTowers30.Ordinary

