import OrbDickson29
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrimeOrb.Dickson29
open Polynomial

theorem W_first (k : ℕ) (B : ℤ) : (W k 1).eval B = B := by
  rw [W, dickson_one, eval_X]

private theorem initial_eval (k : ℕ) (B : ℤ) : (W k 0).eval B = 2 := by
  simp only [W, dickson_zero]
  norm_num

private theorem step_eval (k j : ℕ) (B : ℤ) :
    (W k (j+2)).eval B = B*(W k (j+1)).eval B - (k:ℤ)^2*(W k j).eval B := by
  unfold W
  rw [dickson_add_two, eval_sub, eval_mul, eval_X, eval_mul, eval_C]

private theorem half_lower {k j : ℕ} {B Y : ℤ} (hB : 0 < B)
    (hcap : 2*(k:ℤ)^3 ≤ B^2) (hjk : j ≤ k)
    (err : B^2*(B^j-Y) ≤ (j:ℤ)*(k:ℤ)^2*B^j) : B^j ≤ 2*Y := by
  have hj : (j:ℤ) ≤ k := by exact_mod_cast hjk
  have h : 2*(j:ℤ)*(k:ℤ)^2 ≤ B^2 := by
    linarith only [hcap, mul_le_mul_of_nonneg_right hj (sq_nonneg (k:ℤ))]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < B^2)
  linarith only [err, mul_le_mul_of_nonneg_right h (pow_nonneg hB.le j)]

/-- At index two the initial value 2 supplies both units of error.
Each further recurrence step adds at most one unit. -/
theorem W_deficit {k : ℕ} {B : ℤ} (hB : 0 < B) (hcap : 2*(k:ℤ)^3 ≤ B^2)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (W k j).eval B ≤ B^j ∧
    B^2*(B^j-(W k j).eval B) ≤ (j:ℤ)*(k:ℤ)^2*B^j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => omega
    | 1 =>
      rw [W_first, pow_one, sub_self, mul_zero]
      exact ⟨le_rfl, by positivity⟩
    | 2 =>
      rw [step_eval k 0, initial_eval, W_first]
      constructor
      · linarith only [sq_nonneg (k:ℤ)]
      · norm_num
        <;> exact le_of_eq (by ring)
    | n+3 =>
      obtain ⟨hu,he⟩ := ih (n+2) (by omega) (by omega) (by omega)
      obtain ⟨hv,hf⟩ := ih (n+1) (by omega) (by omega) (by omega)
      have hlo := half_lower hB hcap (show n+1 ≤ k by omega) hf
      have hpos : 0 ≤ (W k (n+1)).eval B := by
        have := pow_pos hB (n+1)
        omega
      rw [step_eval k (n+1), pow_succ' B (n+2)]
      constructor
      · exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hpos)).trans
          (mul_le_mul_of_nonneg_left hu hB.le)
      · have hprev := mul_le_mul_of_nonneg_left he hB.le
        have hnext := mul_le_mul_of_nonneg_left hv
          (by positivity : 0 ≤ B^2*(k:ℤ)^2)
        rw [pow_succ' B (n+1)] at hprev ⊢
        push_cast at hprev ⊢
        linarith only [hprev, hnext]

theorem W_growth {k : ℕ} {B : ℤ} (hk : 3 ≤ k) (hB : 0 < B)
    (hcap : 2*(k:ℤ)^3 ≤ B^2) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    0 < (W k j).eval B ∧ B^j ≤ 2*(W k j).eval B ∧ (W k j).eval B ≤ B^j ∧
      (W k (j+1)).eval B ≤ B*(W k j).eval B := by
  obtain ⟨hu,he⟩ := W_deficit hB hcap hj hjk
  have hlo := half_lower hB hcap hjk he
  have hp := pow_pos hB j
  refine ⟨by omega, hlo, hu, ?_⟩
  cases j with
  | zero => omega
  | succ n =>
    rw [step_eval k n]
    refine sub_le_self _ (mul_nonneg (sq_nonneg _) ?_)
    cases n with
    | zero => rw [initial_eval]; decide
    | succ i =>
      have hi : i+1 ≤ k := by omega
      have h := half_lower hB hcap hi (W_deficit hB hcap (by omega) hi).2
      have := pow_pos hB (i+1)
      omega

#print axioms W_first
#print axioms W_deficit
#print axioms W_growth
end PrimeOrb.Dickson29
