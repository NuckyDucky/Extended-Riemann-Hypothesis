import PairOverlap
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open Finset
open scoped Classical
def closePair (H p q : ℕ) : Prop := p ≤ q+H ∧ q ≤ p+H

/-- The centering terms stay with the distant pairs. -/
def far (a b l c : ℝ) (H : ℕ) :=
  (∑ p ∈ S, ∑ q ∈ S.filter (fun q => ¬ closePair H p q), term w a b l p q) +
    center S w a b l c

theorem row_size (H p : ℕ) :
    (S.filter (closePair H p)).card ≤ 2*H+1 := by
  have h : S.filter (closePair H p) ⊆ Finset.Icc (p-H) (p+H) := by
    intro q hq
    obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
    exact mem_Icc.mpr ⟨by omega,hb⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem k_le (p q : ℕ) : kernel a b l p q ≤ kernel a b l p p := by
  simp only [kernel,min_self,max_self]
  exact max_le_max (sub_le_sub (exp_le_exp.mpr (min_le_min le_rfl (min_le_left _ _)))
    (exp_le_exp.mpr (max_le_max le_rfl (le_max_left _ _)))) le_rfl

theorem term_diag (p : ℕ) : 0 ≤ term w a b l p p :=
  mul_nonneg (mul_self_nonneg _) (le_max_right _ _)

theorem term_bound (p q : ℕ) :
    |term w a b l p q| ≤ (term w a b l p p + term w a b l q q)/2 := by
  have h1 := mul_le_mul_of_nonneg_left (k_le a b l p q) (mul_self_nonneg (w p))
  have he : kernel a b l q p = kernel a b l p q := by
    unfold kernel
    rw [min_comm (log q) (log p),max_comm (log q-l) (log p-l)]
  have h2 := mul_le_mul_of_nonneg_left (k_le a b l q p) (mul_self_nonneg (w q))
  rw [he] at h2
  have hn : 0 ≤ kernel a b l p q := le_max_right _ _
  unfold term
  exact abs_le.mpr ⟨by linarith only [h1,h2,mul_nonneg (sq_nonneg (w p+w q)) hn],
    by linarith only [h1,h2,mul_nonneg (sq_nonneg (w p-w q)) hn]⟩

/-- Ordered pairs in both directions, including the diagonal. -/
theorem remove_near (H : ℕ) :
    |energy S w a b l c - far S w a b l c H| ≤
    (2*(H:ℝ)+1)*(∑ p ∈ S, term w a b l p p) := by
  let A (p q : ℕ) := if closePair H p q then term w a b l p p else 0
  have hrow (p : ℕ) : ∑ q ∈ S, A p q ≤ (2*(H:ℝ)+1)*term w a b l p p := by
    dsimp only [A]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (term_diag _ _ _ _ _)
    exact_mod_cast row_size S H p
  have eq : energy S w a b l c - far S w a b l c H =
      ∑ p ∈ S, ∑ q ∈ S, if closePair H p q then term w a b l p q else 0 := by
    rw [energy_eq,far,add_sub_add_right_eq_sub,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : closePair H p q <;> simp [h]
  rw [eq]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (A p q + A q p)/2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      have symm : closePair H q p ↔ closePair H p q := and_comm
      dsimp only [A]
      simp only [symm]
      by_cases h : closePair H p q
      · simp only [ite_eq_left h]
        exact term_bound w a b l p q
      · simp [h]
    _ = ∑ p ∈ S, ∑ q ∈ S, A p q := by
      simp only [← sum_div, sum_add_distrib]
      linarith only [sum_comm (s := S) (t := S) (f := A)]
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun p _ => hrow p

theorem diag_single {p N : ℕ} (hp : 1 ≤ p) (hn : p ≤ N)
    (hw : |w p| ≤ log p / p) :
    term w a b l p p ≤ (log N)^2 * (p:ℝ)⁻¹ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hk : kernel a b l p p ≤ (p:ℝ) := by
    apply max_le _ hp'.le
    exact (sub_le_self _ (exp_pos _).le).trans ((exp_le_exp.mpr
      ((min_le_right _ _).trans (min_le_left _ _))).trans (exp_log hp').le)
  have h := hw.trans (div_le_div_of_nonneg_right (log_le_log hp' (Nat.cast_le.mpr hn)) hp'.le)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  unfold term
  rw [← pow_two]
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hh hp'.le).trans_eq ?_
  field_simp

def shortCost (H N : ℕ) := (2*(H:ℝ)+1)*(log N)^2*(1+log N)

theorem short_bound (H N : ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hw : ∀ p ∈ S, |w p| ≤ log p / p) :
    |energy S w a b l c - far S w a b l c H| ≤ shortCost H N := by
  have hh : ∑ p ∈ Finset.Icc 1 N, (p:ℝ)⁻¹ ≤ 1 + log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  refine (remove_near S w a b l c H).trans ?_
  unfold shortCost
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ p ∈ S, (log N)^2 * (p:ℝ)⁻¹ := sum_le_sum fun p hp =>
      diag_single w a b l (mem_Icc.mp (hS hp)).1 (mem_Icc.mp (hS hp)).2 (hw p hp)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hS
        (fun p _ _ => by positivity)).trans hh) (sq_nonneg _)

end
end CylinderBand

#print axioms CylinderBand.row_size
#print axioms CylinderBand.k_le
#print axioms CylinderBand.term_diag
#print axioms CylinderBand.term_bound
#print axioms CylinderBand.remove_near
#print axioms CylinderBand.diag_single
#print axioms CylinderBand.short_bound
