import HelixBinomial
import HelixActive

/-! On the diagonal d = k both parts of the grid population
reduce separately to the same central binomial coefficient. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset

theorem quiet_three (d k : ℕ) : equalCount d (3^k) = lag d k := by
  induction d generalizing k with
  | zero =>
    rw [quiet_start (by positivity)]
    cases k with
    | zero => decide
    | succ k =>
      have hp : 3 ∣ 3^(k+1) := by rw [pow_succ];exact dvd_mul_left _ _
      simp [hp,lag,bin]
  | succ d ih =>
    rw [quiet_step d (by positivity),Nat.sum_divisors_prime_pow Nat.prime_three]
    simp_rw [ih]
    exact lag_step d k

theorem quiet_six (d k : ℕ) : equalCount d (2*3^k) = (d+1)*lag d k := by
  induction d generalizing k with
  | zero =>
    rw [quiet_start (by positivity)]
    cases k with
    | zero => decide
    | succ k =>
      have hp : 3 ∣ 2*3^(k+1) :=
        dvd_mul_of_dvd_right (by rw [pow_succ];exact dvd_mul_left _ _) _
      simp [hp,lag,bin]
  | succ d ih =>
    rw [quiet_step d (by positivity),double_sum]
    simp_rw [quiet_three,ih]
    rw [← mul_sum,lag_step]
    ring

theorem live_six {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (active ps (2*3^k)).ncard = (ps.length+2)*bin ps.length k := by
  have hn : 0 < 2*3^k := by positivity
  have hf : (grids ps (2*3^k)).Finite := by
    rw [grids_image hi hn]
    exact (finite_marks _ hn).image _
  have hm : silent ps (2*3^k) ⊆ grids ps (2*3^k) := fun _ h => h.1
  rw [active,Set.ncard_sdiff hm (hf.subset hm),grids_count hi hn,silent_count hi hn,
    level_six,quiet_six,Nat.add_sub_cancel]

theorem silent_diagonal {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    2 * (silent ps (2*3^ps.length)).ncard =
      (ps.length+1) * ps.length.centralBinom := by
  rw [silent_count hi (by positivity),quiet_six,mul_left_comm,lag_diagonal _ hd]

theorem active_diagonal {ps : List ℕ} (hi : independent ps) :
    (active ps (2*3^ps.length)).ncard = (ps.length+2) * ps.length.centralBinom := by
  rw [live_six hi,bin_diagonal]

theorem uncolored_weight {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    (active ps (2*3^ps.length)).ncard =
      2 * (silent ps (2*3^ps.length)).ncard + ps.length.centralBinom := by
  rw [active_diagonal hi,silent_diagonal hi hd]
  ring

#print axioms quiet_six
#print axioms live_six
#print axioms silent_diagonal
#print axioms active_diagonal
#print axioms uncolored_weight
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
