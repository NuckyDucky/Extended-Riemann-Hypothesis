module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! ## A lower bound for arbitrary widths and slope drops

Write y j for the cumulative log width before step j divided by 2d.
The bill is the geometric part of one application of the peak estimate
per step. A different way to price a tent need not obey this model.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Strips.Optimization
open Real Finset
set_option maxHeartbeats 1500000
variable {d : ℝ}

def stepSize (d : ℝ) := log (1+1/d)
def factor (d : ℝ) := (d+1)*exp (d*stepSize d)
def atom (d : ℝ) (y : ℕ → ℝ) (j : ℕ) := exp (d*(y (j+1) - y j) - y j)
def bill (d : ℝ) (y δ : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, atom d y j ^ 2 / δ j

lemma tangent (hd : 0 < d) (u : ℝ) :
    factor d * (1 - exp (-u)) ≤ exp (d*u) := by
  let x := stepSize d
  have h := add_one_le_exp (d*(u-x))
  have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (x-u)) hd.le
  have e : exp (d*(u-x)) + d*exp (x-u) ≥ d+1 := by linarith only [h,h']
  have t : d * exp x = d+1 := by
    change d * exp (log (1+1/d)) = _
    rw [exp_log (by positivity)]
    field_simp
  rw [sub_eq_add_neg x u,exp_add,← mul_assoc d (exp x),t] at e
  have r : exp (d*(u-x))*exp (d*x) = exp (d*u) := by
    rw [← exp_add]; congr 1; ring
  change (d+1)*exp (d*x)*(1-exp (-u)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right e (exp_pos (d*x)).le,r]

lemma atom_bound (hd : 0 < d) (y : ℕ → ℝ) (j : ℕ) :
    factor d * (exp (-y j) - exp (-y (j+1))) ≤ atom d y j := by
  have h := mul_le_mul_of_nonneg_right (tangent hd (y (j+1) - y j)) (exp_pos (-y j)).le
  have e : exp (-(y (j+1) - y j)) * exp (-y j) = exp (-y (j+1)) := by
    rw [← exp_add]; congr 1; ring
  rw [atom,sub_eq_add_neg (d*(y (j+1) - y j)) (y j),exp_add]
  linarith only [h,congrArg (fun t => factor d * t) e]

theorem floor (hd : 0 < d) {y δ : ℕ → ℝ} (n : ℕ) (start : y 0 = 0)
    (finish : 0 ≤ y n) (pos : ∀ i ∈ range n, 0 < δ i)
    (budget : ∑ i ∈ range n, δ i ≤ 1) :
    (factor d * (1-exp (-y n)))^2 ≤ bill d y δ n := by
  rcases n with _|n
  · simp [bill,start]
  have sum : factor d * (1-exp (-y (n+1))) ≤ ∑ j ∈ range (n+1), atom d y j := by
    have h := sum_le_sum (s:=range (n+1)) (fun j _ => atom_bound hd y j)
    rw [← mul_sum, sum_range_sub' (fun j => exp (-y j)),start,neg_zero,exp_zero] at h
    exact h
  have h1 : 0 ≤ 1-exp (-y (n+1)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h2 := sum_pos pos (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  exact (pow_le_pow_left₀ (mul_nonneg (by unfold factor; positivity) h1) sum 2).trans
    ((le_div_iff₀ h2).mpr (mul_le_of_le_one_right (sq_nonneg _) budget)
       |>.trans (sq_sum_div_le_sum_sq_div _ (atom d y) pos))

#print axioms tangent
#print axioms floor
end PrimeOrb.Strips.Optimization
