import HelixPrimeSums
import Mathlib.Data.Nat.Choose.Central

/-! Closed forms on two sequences of heights. These count entire grids,
including the residual sign, with all factorizations of color zero merged. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset

def bin (d k : ℕ) := (k+d).choose d
def lag (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bin d n

theorem bin_step (d k : ℕ) :
    (∑ j ∈ range (k+1), bin d j) = bin (d+1) k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [sum_range_succ,ih,add_comm (bin (d+1) k)]
    unfold bin
    rw [show k+1+(d+1) = (k+1+d)+1 by omega, Nat.choose_succ_succ]
    rw [show k+(d+1) = k+1+d by omega]

theorem lag_step (d k : ℕ) :
    (∑ j ∈ range (k+1), lag d j) = lag (d+1) k := by
  rw [sum_range_succ',lag,add_zero]
  cases k with
  | zero => simp [lag]
  | succ k => exact bin_step d k

theorem level_three (d k : ℕ) :
    total d (3^k) = bin d k + lag d k := by
  induction d generalizing k with
  | zero => rw [start_power];cases k <;> simp [lag,bin]
  | succ d ih =>
    rw [divisor_step d (by positivity),Nat.sum_divisors_prime_pow Nat.prime_three]
    simp_rw [ih]
    rw [sum_add_distrib,bin_step,lag_step]

theorem level_six (d k : ℕ) :
    total d (2*3^k) = (d+2) * bin d k + (d+1) * lag d k := by
  induction d generalizing k with
  | zero => rw [start_double];cases k <;> simp [lag,bin]
  | succ d ih =>
    rw [divisor_step d (by positivity),double_sum]
    simp_rw [level_three,ih]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,bin_step,lag_step]
    ring

theorem bin_diagonal (d : ℕ) : bin d d = d.centralBinom := by
  rw [bin, Nat.centralBinom_eq_two_mul_choose, two_mul]

theorem lag_diagonal (d : ℕ) (hd : 0 < d) : 2 * lag d d = d.centralBinom := by
  cases d with
  | zero => omega
  | succ n =>
    rw [lag,bin,Nat.centralBinom_eq_two_mul_choose,two_mul (n+1),
      show n+1+(n+1) = (n+(n+1))+1 by omega,Nat.choose_succ_succ,two_mul]
    rw [Nat.choose_symm_of_eq_add (show n + (n+1) = n + (n+1) from rfl)]

theorem diagonal (d : ℕ) (hd : 0 < d) :
    2 * total d (2*3^d) = (3*d+5) * d.centralBinom := by
  rw [level_six,bin_diagonal]
  calc
    _ = 2*(d+2)*d.centralBinom + (d+1)*(2*lag d d) := by ring
    _ = _ := by rw [lag_diagonal d hd];ring

theorem grid_diagonal {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    2 * (grids ps (2*3^ps.length)).ncard = (3*ps.length+5) * ps.length.centralBinom := by
  rw [grids_count hi (by positivity),diagonal _ hd]

#print axioms level_three
#print axioms level_six
#print axioms diagonal
#print axioms grid_diagonal
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
