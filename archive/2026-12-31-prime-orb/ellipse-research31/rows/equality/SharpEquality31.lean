import Rows31
import Mathlib.Algebra.Ring.Periodic

noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse

private theorem tiny_cover (D : ℕ) (hD : D ≤ 5) (s k : ℤ) (h : normRow s k ≤ D) :
    s ∈ ({-1,0,1} : Finset ℤ) ∧ k ∈ ({-1,0,1} : Finset ℤ) := by
  have ht : normRow s k ≤ 5 := by omega
  have hid := row_identity s k
  have hs : s^2 ≤ 3 := by
    have hn := sq_nonneg (3*s + (if s%2 = 0 then 4 else 0) + 8*k)
    omega
  have ha : -1 ≤ s := by by_contra! hh; nlinarith
  have hb : s ≤ 1 := by by_contra! hh; nlinarith
  have hq : (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 ≤ 80 := by
    nlinarith [sq_nonneg s]
  have h1 : -8 ≤ 3*s + (if s%2 = 0 then 4 else 0) + 8*k := by by_contra! he; nlinarith
  have h2 : 3*s + (if s%2 = 0 then 4 else 0) + 8*k ≤ 8 := by by_contra! he; nlinarith
  simp only [mem_insert,mem_singleton]
  by_cases he : s%2 = 0 <;> simp only [he, ite_true, ite_false] at h1 h2 <;> omega

theorem prefix_five (h : ℤ → ℂ) (D : ℕ) (hD : 1 ≤ D) (hU : D ≤ 5) :
    (∑ n ∈ Icc (1 : ℕ) D, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n) =
      h 1 - (if 2 ≤ D then h 2 else 0) - (if 3 ≤ D then h 3 else 0) := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [mul_sum]
  have hr := rows_generic h D _ _ (tiny_cover D hU)
  calc
    _ = (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hr]
      norm_num [sum_insert,row,normRow]
      split_ifs <;> first | omega | ring

/-- For every integer lower cutoff K from 1 through 5, equality is attained
at X = K in the uniform bound c sqrt(X/K). -/
theorem sharp_at_start (K : ℕ) (hK : 1 ≤ K) (hU : K ≤ 5) :
    ∃ (c : ℕ) (h : ℤ → ℂ), 0 < c ∧ Function.Periodic h (c : ℤ) ∧
      (∀ n, ‖h n‖ ≤ 1) ∧
      ‖∑ n ∈ Icc (1 : ℕ) ⌊(K : ℝ)⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n‖ =
      (c:ℝ) * Real.sqrt ((K:ℝ)/K) := by
  have hn : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  rw [Nat.floor_natCast,div_self hn,Real.sqrt_one]
  by_cases he : K = 2
  · refine ⟨2, fun n => if n%2 = 0 then -1 else 1, by decide, ?_, ?_, ?_⟩
    · intro n
      simp
    · intro n
      by_cases hx : n%2 = 0 <;> simp [hx]
    · rw [prefix_five (fun n => if n%2 = 0 then -1 else 1) _ hK hU,he]
      norm_num
  · refine ⟨1, fun _ => 1, by decide, fun _ => rfl, fun _ => by simp, ?_⟩
    rw [prefix_five (fun _ => 1) _ hK hU]
    rcases (show K = 1 ∨ 3 ≤ K by omega) with h|h
    · norm_num [h]
    · norm_num [h,show 2 ≤ K by omega]

#print axioms prefix_five
#print axioms sharp_at_start
end E31

