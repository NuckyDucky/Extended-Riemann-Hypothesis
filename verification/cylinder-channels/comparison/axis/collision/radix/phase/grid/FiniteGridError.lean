import FiniteGridBound

/-!
# A bound for the finite polynomial

Use the same base index n in every row through k. All those rows use
the same sample list at n, 2n, ..., (k+1)n. Each bound below is finite.
-/
noncomputable section
namespace FieldTarget.FiniteGrid

open Filter Topology Recovery
open Prefix (x rate)

def error (j n : ℕ) := (n:ℝ)^j * rate n + (n:ℝ)⁻¹
def loss (k n : ℕ) :=
  ∑ j ∈ Finset.range (k+1), budget j * error j n * (k:ℝ)^j
def poly (u : ℕ → ℂ) (k n : ℕ) (s : ℂ) :=
  ∑ j ∈ Finset.range (k+1), extract j n u * (s-1)^j

theorem error_nonneg (j n : ℕ) : 0 ≤ error j n := by
  unfold error rate
  positivity

variable {H : ℂ → ℂ} {u : ℕ → ℂ} {C : ℝ} {n : ℕ}

theorem local_error (h : Differentiable ℂ H) (hC : 0 ≤ C)
    (hn : 0 < n) (good : ∀ m, n ≤ m → ‖H (x m) - u m‖ ≤ C * rate m)
    (k : ℕ) (i : Fin (k+1)) :
    ‖(n:ℂ)^k * (u (i.val.succ*n) - sectionSum (taylor H) k (i.val.succ*n))‖ ≤
      C * ((n:ℝ)^k * rate n) + (n:ℝ)⁻¹ * mass H := by
  let m := i.val.succ*n
  have hm : n ≤ m := Nat.le_mul_of_pos_left n i.val.succ_pos
  have hg : ‖u m - H (x m)‖ ≤ C * rate n := by
    rw [norm_sub_rev]
    exact (good m hm).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm) hC)
  have hb := (norm_sub_le_norm_sub_add_norm_sub (u m) (H (x m))
    (sectionSum (taylor H) k m)).trans (add_le_add hg (remainder h k hn hm))
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)^k)).trans_eq ?_
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_add,pow_succ (n:ℝ)⁻¹,inv_pow,← mul_assoc _ _ (mass H),
    ← mul_assoc _ _ (n:ℝ)⁻¹,mul_inv_cancel₀ (pow_ne_zero k hn'),one_mul,mul_left_comm]

theorem coefficient_error (h : Differentiable ℂ H) (hC : 0 ≤ C)
    (hn : 0 < n) (good : ∀ m, n ≤ m → ‖H (x m) - u m‖ ≤ C * rate m) (k : ℕ) :
    ‖extract k n u - taylor H k‖ ≤ (C + mass H) * (budget k * error k n) := by
  have hm : 0 ≤ mass H := tsum_nonneg (fun _ => norm_nonneg _)
  have hn' : 0 ≤ (n:ℝ)^k * rate n := mul_nonneg (by positivity) (Prefix.rate_pos n).le
  rw [difference _ _ _ _ hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (k+1), entry k * ((C + mass H) * error k n) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      refine mul_le_mul (inverse_entry k (Fin.last k) i) ?_ (norm_nonneg _) (Real.exp_pos _).le
      refine (local_error h hC hn good k i).trans ?_
      unfold error
      rw [mul_add (C + mass H),mul_comm _ (mass H)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm) hn')
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,budget]
      ring

theorem polynomial_error (h : Differentiable ℂ H) (hC : 0 ≤ C)
    (hn : 0 < n) (good : ∀ m, n ≤ m → ‖H (x m) - u m‖ ≤ C * rate m)
    {k : ℕ} {s : ℂ} (hs : ‖s-1‖ ≤ k) :
    ‖poly u k n s - ∑ j ∈ Finset.range (k+1), taylor H j * (s-1)^j‖ ≤
      (C + mass H) * loss k n := by
  have hm : 0 ≤ mass H := tsum_nonneg (fun _ => norm_nonneg _)
  rw [poly,← Finset.sum_sub_distrib,loss,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← sub_mul,norm_mul,norm_pow,← mul_assoc (C + mass H)]
  exact mul_le_mul (coefficient_error h hC hn good j)
    (pow_le_pow_left₀ (norm_nonneg _) hs j) (by positivity)
    (mul_nonneg (add_nonneg hC hm) (mul_nonneg (budget_nonneg _) (error_nonneg _ _)))

end FieldTarget.FiniteGrid
end

#print axioms FieldTarget.FiniteGrid.error_nonneg
#print axioms FieldTarget.FiniteGrid.local_error
#print axioms FieldTarget.FiniteGrid.coefficient_error
#print axioms FieldTarget.FiniteGrid.polynomial_error
