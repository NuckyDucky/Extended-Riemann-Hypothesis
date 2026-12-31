import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PrimeOrb.Fejer31
noncomputable section

/-- A primitive majorizing the reciprocal square on the punctured integer line. -/
def potential (k : ℤ) : ℝ :=
  if k < 0 then 1 / (-(k : ℝ))
  else if 1 < k then 4 - 1 / ((k : ℝ) - 1) else 2

theorem bounds (k : ℤ) : 0 ≤ potential k ∧ potential k ≤ 4 := by
  unfold potential
  split
  · rename_i h
    have hk : (1:ℝ) ≤ -(k:ℝ) := by exact_mod_cast (show 1 ≤ -k by omega)
    have hp : 0 < -(k:ℝ) := by linarith
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  · split
    · rename_i h
      have hk : (1:ℝ) ≤ (k:ℝ)-1 := by exact_mod_cast (show 1 ≤ k-1 by omega)
      have hp : 0 < (k:ℝ)-1 := by linarith
      have hu : (1:ℝ)/((k:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      have hl : 0 ≤ (1:ℝ)/((k:ℝ)-1) := by positivity
      constructor <;> linarith
    · norm_num

private theorem diff {x : ℝ} (hx : 1 < x) :
    1 / x^2 ≤ 1 / (x-1) - 1 / x := by
  have hp : 0 < x := by linarith
  have hq : 0 < x - 1 := by linarith
  field_simp
  linarith

theorem increment (k : ℤ) :
    1 / (k:ℝ)^2 ≤ potential (k+1) - potential k := by
  rcases lt_trichotomy k 0 with h|h|h
  · by_cases ha : k = -1
    · subst k; norm_num [potential]
    rw [potential,if_pos (by omega),potential,if_pos h]
    push_cast
    have hn : (1:ℝ) < -(k:ℝ) := by exact_mod_cast (show 1 < -k by omega)
    rw [show -((k:ℝ)+1) = -(k:ℝ)-1 by ring]
    simpa only [neg_sq] using diff hn
  · subst k; norm_num [potential]
  · by_cases ha : k = 1
    · subst k; norm_num [potential]
    simp only [potential, if_neg (show ¬ k+1 < 0 by omega), if_pos (show 1 < k+1 by omega),
      if_neg (show ¬ k < 0 by omega), if_pos (show 1 < k by omega), Int.cast_add, Int.cast_one,
      add_sub_cancel_right]
    have hp : (1:ℝ) < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    linarith [diff hp]

/-- The direct and reflected terms telescope outwards from the same boundary. -/
theorem row_bound (N i : ℕ) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  let F := fun j : ℕ => potential ((i:ℤ)+j+1) - potential ((i:ℤ)-j+1)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hl := increment ((i:ℤ)-j)
      have hr := increment ((i:ℤ)+j+1)
      push_cast at hl hr
      have hd : (if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) = 1/((i:ℝ)-j)^2 := by
        split
        · subst j; simp
        · rfl
      rw [hd]
      unfold F
      rw [show (i:ℤ)+(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)+j+1+1 by omega,
          show (i:ℤ)-(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)-j by omega]
      linarith only [hl,hr]
    _ ≤ 4 := by
      rw [Finset.sum_range_sub,show F 0 = 0 by simp [F],sub_zero]
      exact (sub_le_self _ (bounds _).1).trans (bounds _).2

theorem row_sum (N : ℕ) {i : ℕ} (hi : i<N) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  clear hi
  exact row_bound N i

#print axioms bounds
#print axioms increment
#print axioms row_bound
#print axioms row_sum
end
end PrimeOrb.Fejer31

