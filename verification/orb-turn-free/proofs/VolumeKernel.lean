import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Matches the cylinder measure to the arithmetic weight.
The integration argument uses the same interval integral API as
PrimeHorn.Planimeter.signed_cell_integral. This file is independent
of the cylinder and price libraries. The residue lemmas below concern
the endpoint expression, not the separation of prime logarithms.
-/
noncomputable section
namespace PrimeOrb.Volume
open MeasureTheory Real

def W (u : ℝ) := 2 * Real.exp (-u/2) - 8/3 * Real.exp (-3*u/2)
def Φ (x : ℝ) := 2/x - 4/(3*x^2)

theorem W_nonneg {u : ℝ} (hu : 2 ≤ Real.exp u) : 0 ≤ W u := by
  have h : W u = (2 * Real.exp u - 8/3) * Real.exp (-3*u/2) := by
    rw [W, sub_mul, mul_assoc, ← Real.exp_add, show u + -3*u/2 = -u/2 by ring]
  rw [h]
  exact mul_nonneg (by linarith) (Real.exp_pos _).le

lemma primitive (u : ℝ) :
    W u * exp (-u/2) = 2 * Real.exp ((-1)*u) - 8/3 * Real.exp ((-2)*u) := by
  rw [W, sub_mul,mul_assoc,mul_assoc (8/3 : ℝ), ← Real.exp_add, ← Real.exp_add]
  rw [show -u/2 + -u/2 = -1*u by ring, show -3*u/2 + -u/2 = -2*u by ring]

theorem kernel_integral (a b : ℝ) :
    (∫ u in a..b, W u * exp (-u/2)) = Φ (exp a) - Φ (exp b) := by
  simp_rw [primitive]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun u : ℝ => (2:ℝ)*exp (-1*u)) by fun_prop).intervalIntegrable a b)
    ((show Continuous (fun u : ℝ => 8/3*exp (-2*u)) by fun_prop).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-2:ℝ) ≠ 0),
    integral_exp, integral_exp, smul_eq_mul, smul_eq_mul]
  have hh (x : ℝ) : exp (-2*x) = ((exp x)^2)⁻¹ := by
    rw [show -2*x = -(x+x) by ring,Real.exp_neg,Real.exp_add,pow_two]
  rw [hh,hh,neg_one_mul,neg_one_mul,Real.exp_neg,Real.exp_neg,Φ,Φ]
  field_simp
  ring

theorem full_pulse {x : ℝ} (h : 0 < x) :
    (∫ u in Real.log x..Real.log (2*x), W u * exp (-u/2)) = (x-1)/x^2 := by
  rw [kernel_integral,Real.exp_log h,Real.exp_log (by positivity),Φ,Φ]
  field_simp
  ring

theorem log_pulse {x : ℝ} (h : 0 < x) :
    (∫ u in Real.log x..Real.log (2*x), Real.log x * (W u * exp (-u/2))) =
       (x-1)/x^2 * Real.log x := by
  rw [intervalIntegral.integral_const_mul,full_pulse h,mul_comm]

def mark (m : ℤ) : Prop := m = 0 ∨ m = 1 ∨ m = -2
def signs (m t : ℤ) : Prop := m = 0 ∨ t = 1 ∨ t = -1
def readout (m s t : ℤ) := m * (-4*s + t)

theorem endpoint_set {m s t : ℤ} (hm : mark m) (hs : signs m s) (ht : signs m t) :
    (m = 0 ∧ |readout m s t| = 0) ∨
    (m = 1 ∧ (|readout m s t| = 3 ∨ |readout m s t| = 5)) ∨
    (m = -2 ∧ (|readout m s t| = 6 ∨ |readout m s t| = 10)) := by
  rcases hm with rfl|rfl|rfl
  · simp [readout]
  all_goals
    simp only [signs] at hs ht
    rcases hs with h|rfl|rfl <;> rcases ht with g|rfl|rfl <;> norm_num [readout] at *

theorem endpoint_unique {m n s t u v p : ℤ} (hp : 20 < p)
    (hm : mark m) (hs : signs m s) (ht : signs m t)
    (hn : mark n) (hu : signs n u) (hv : signs n v)
    (he : p ∣ readout m s t - readout n u v) : m = n := by
  have a := endpoint_set hm hs ht
  have b := endpoint_set hn hu hv
  have b1 : |readout m s t| ≤ 10 := by omega
  have b2 : |readout n u v| ≤ 10 := by omega
  have hb : |readout m s t - readout n u v| < p :=
    lt_of_le_of_lt (abs_sub _ _) (by omega)
  have heq : readout m s t - readout n u v = 0 := by
    by_contra h
    have hdiv : p ∣ |readout m s t - readout n u v| := by
      rcases le_total 0 (readout m s t - readout n u v) with hpos|hneg
      · rwa [abs_of_nonneg hpos]
      · rw [abs_of_nonpos hneg]
        exact dvd_neg.mpr he
    exact hb.not_ge (Int.le_of_dvd (abs_pos.mpr h) hdiv)
  rw [sub_eq_zero.mp heq] at a
  omega

#print axioms W_nonneg
#print axioms kernel_integral
#print axioms full_pulse
#print axioms log_pulse
#print axioms endpoint_set
#print axioms endpoint_unique
end PrimeOrb.Volume
end
