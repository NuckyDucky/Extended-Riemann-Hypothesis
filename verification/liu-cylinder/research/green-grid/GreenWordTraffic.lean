import GreenLivePrice
import Mathlib.NumberTheory.Chebyshev

namespace GreenWordTraffic
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenRankCarry GreenTraffic

theorem exits (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, |exitAt f k| = ∑ k ∈ range ((n+1)/2), |f k| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, exitAt]
    split
    · rename_i h
      rw [show (n+1)/2 = n/2 by omega, show (n+1+1)/2 = n/2+1 by omega, sum_range_succ]
    · rename_i h
      rw [show (n+1+1)/2 = (n+1)/2 by omega, abs_zero, add_zero]

theorem coefficient (P : PlaceChoices) (k : ℕ) :
    |discriminant23PrimeLogWeight k| ≤ 2 * (if k.Prime then Real.log k else 0) := by
  rw [classify P]
  by_cases hp : k.Prime
  · rw [ite_eq_left hp, abs_le]
    have h := Real.log_natCast_nonneg k
    unfold turn green
    split_ifs <;> constructor <;> linarith
  · simp [turn, green, greenStep, hp]

theorem prefix_bound (P : PlaceChoices) (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ k < n, (k:ℝ) ≤ x) :
    (∑ k ∈ range n, |discriminant23PrimeLogWeight k|) ≤ 2 * (Real.log 4 * x) := by
  refine (sum_le_sum (s := range n) fun k _ => coefficient P k).trans ?_
  rw [← mul_sum, ← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hx)
  rw [Chebyshev.theta_eq_sum_Icc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hr,hp⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (h k (mem_range.mp hr))⟩,hp⟩
  · exact fun k _ _ => Real.log_natCast_nonneg k

theorem sharp (P : PlaceChoices) (n : ℕ) :
    (∑ k ∈ range n, |increment k|) ≤ (3 * Real.log 4) * (n:ℝ) := by
  have ha := prefix_bound P n n (by positivity) (fun _ h => Nat.cast_le.mpr h.le)
  have hb := prefix_bound P ((n+1)/2) ((n:ℝ)/2) (by positivity) (by
    intro k hk
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show k*2 ≤ n by omega))
  have he (k : ℕ) : |increment k| ≤
      |discriminant23PrimeLogWeight k| + |exitAt discriminant23PrimeLogWeight k| := by
    rw [increment, upper_edge, lower_edge]
    exact abs_sub _ _
  refine (sum_le_sum (s := range n) fun k _ => he k).trans ?_
  rw [sum_add_distrib, exits]
  linarith only [ha,hb]

theorem budget (P : PlaceChoices) (n : ℕ) :
    (∑ k ∈ range n, |increment k|) ≤ (4 * Real.log 4) * (n:ℝ) := by
  refine (sharp P n).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith only [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

#print axioms exits
#print axioms coefficient
#print axioms prefix_bound
#print axioms sharp
#print axioms budget
end GreenWordTraffic
