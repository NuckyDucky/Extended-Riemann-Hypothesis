import Mathlib

/- Positive running sums and the exact terminal term.
   f(j)=1/j² for j≥1. For complex data apply the identity to both components. -/
noncomputable section
open Finset
namespace DeltaEnergy

def before (S : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  ∑ n ∈ S, if n ≤ j then a n else 0

def contribution (a b : ℝ) (n m j : ℕ) : ℝ :=
  if max n m ≤ j then a*b else 0

lemma expand (S : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    before S a j ^ 2 =
    ∑ n ∈ S, ∑ m ∈ S, contribution (a n) (a m) n m j := by
  unfold before
  rw [sq,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [contribution,max_le_iff]
  split_ifs <;> simp_all

theorem tail (f : ℕ → ℝ) (n m N : ℕ) (a b : ℝ) :
    (∑ j ∈ range N, (f j - f (j+1)) * contribution a b n m j) +
      f N * contribution a b n m N =
      f (max n m) * contribution a b n m N := by
  induction N with
  | zero =>
    simp only [sum_range_zero,zero_add,contribution]
    split
    · rename_i h
      rw [Nat.eq_zero_of_le_zero h]
    · ring
  | succ N ih =>
    rw [sum_range_succ]
    unfold contribution at ih ⊢
    by_cases h : max n m ≤ N
    · rw [ite_eq_left h] at ih
      rw [ite_eq_left h, ite_eq_left (Nat.le_succ_of_le h)]
      linarith only [ih]
    · rw [ite_eq_right h] at ih
      rw [ite_eq_right h]
      by_cases g : max n m ≤ N+1
      · rw [ite_eq_left g]
        rw [show max n m=N+1 by omega] at ih ⊢
        linarith only [ih]
      · rw [ite_eq_right g]
        linarith only [ih]

theorem energy (S : Finset ℕ) (a f : ℕ → ℝ) (N : ℕ) (h : ∀ n ∈ S, n ≤ N) :
    (∑ j ∈ range N, (f j-f (j+1)) * before S a j ^ 2) + f N * before S a N ^ 2 =
    ∑ n ∈ S, ∑ m ∈ S, f (max n m)*(a n*a m) := by
  simp_rw [expand, mul_sum]
  rw [sum_comm (s := range N), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm (s := range N), ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [tail]
  exact congrArg (f (max n m) * ·) (ite_eq_left (max_le (h n hn) (h m hm)))

theorem nonneg (S : Finset ℕ) (a f : ℕ → ℝ) (N : ℕ)
    (h : ∀ n ∈ S, n ≤ N) (hf : 0 ≤ f N) (hd : ∀ j < N, f (j+1) ≤ f j) :
    0 ≤ ∑ n ∈ S, ∑ m ∈ S, f (max n m)*(a n*a m) := by
  rw [← energy S a f N h]
  refine add_nonneg (sum_nonneg fun j hj => ?_) (by positivity)
  exact mul_nonneg (sub_nonneg.mpr (hd _ (mem_range.mp hj))) (sq_nonneg _)

#print axioms expand
#print axioms tail
#print axioms energy
#print axioms nonneg
end DeltaEnergy
