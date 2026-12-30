import GreenFixedSuffix
import GreenFixedMotion

noncomputable section
namespace GreenFixedDrift
open FieldTarget GreenFieldPulse GreenFixedSuffix GreenFixedMotion
open GreenTraffic (exitAt)
open DyadicPrimeWindow Finset Real
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def atom (k n : ℕ) := if k < n then coeff L n / log n else 0
def changeAt (k n : ℕ) := atom L k n - exitAt (atom L k) n

/-- Histories start at cell 3, so only changes at 4 and later are needed. -/
def loss (Q i k : ℕ) :=
  ∑ n ∈ Ico (max 4 (i+1-Q)) (i+1), |changeAt L k n|

theorem nonneg (Q i k : ℕ) : 0 ≤ loss L Q i k := sum_nonneg fun _ _ => abs_nonneg _

theorem prefix_eq (k : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    deficit L i k = ∑ n ∈ range (i+1), changeAt L k n := by
  have e (j : ℕ) : ∑ n ∈ range j, exitAt (atom L k) n =
      ∑ n ∈ range ((j+1)/2), atom L k n := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sum_range_succ,ih,exitAt]
      split
      · rw [show (j+1)/2 = j/2 by omega,show (j+1+1)/2 = j/2+1 by omega,sum_range_succ]
      · rw [show (j+1+1)/2 = (j+1)/2 by omega,add_zero]
  have hs : cellIndices i = Ico ((i+1+1)/2) (i+1) := by
    ext n
    simp only [cellIndices,mem_filter,mem_range,mem_Ico]
    omega
  simp only [changeAt,sum_sub_distrib,e,← sum_Ico_eq_sub _ (show (i+1+1)/2 ≤ i+1 by omega)]
  rw [deficit,sum_filter,hs]
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ico.mp hn).1
  have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  unfold atom coeff
  split_ifs <;> first | rfl | field_simp
  all_goals ring

theorem history (k : ℕ) {Q i j : ℕ} (hj : 3 ≤ j) (hji : j ≤ i) (hq : i-j ≤ Q) :
    deficit L i k - deficit L j k ≤ loss L Q i k := by
  rw [prefix_eq L k (hj.trans hji),prefix_eq L k hj,← sum_Ico_eq_sub _ (Nat.succ_le_succ hji)]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)))
  intro n hn
  obtain ⟨a,b⟩ := mem_Ico.mp hn
  exact mem_Ico.mpr ⟨by omega,b⟩

theorem atom_sum {n M : ℕ} (hn : 2 ≤ n) (hm : n ≤ M) :
    ∑ k ∈ range M, step k * |atom L k n| = |coeff L n| := by
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [atom,apply_ite abs,abs_zero,mul_ite,mul_zero]
  rw [← sum_filter,show (range M).filter (fun k => k < n) = range n by
    ext k
    simp only [mem_filter,mem_range]
    omega,← sum_mul,telescope,abs_div,abs_of_pos hl]
  field_simp

theorem single {n M : ℕ} (hn : 4 ≤ n) (hm : n ≤ M) :
    ∑ k ∈ range M, step k * |changeAt L k n| ≤ |inc L n| + 2 := by
  by_cases he : n % 2 = 0
  · have hp : ¬ n.Prime := by
      intro h
      have := h.eq_two_or_odd
      omega
    have hc : coeff L n = 1 := by simp [coeff,hp]
    calc
      _ ≤ ∑ k ∈ range M, step k * (|atom L k n| + |atom L k (n/2)|) := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ?_
        · rw [changeAt,exitAt,ite_eq_left he]
          exact abs_sub _ _
        · unfold step
          cases k with
          | zero => simp
          | succ j => exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib]
        rw [atom_sum L (by omega) hm,atom_sum L (by omega : 2 ≤ n/2) (by omega),
          inc,exitAt,ite_eq_left he,hc,abs_one]
        have ha := abs_sub (1:ℝ) (1-coeff L (n/2))
        rw [sub_sub_cancel,abs_one] at ha
        linarith
  · simp only [changeAt,inc,exitAt,ite_eq_right he,sub_zero]
    rw [atom_sum L (by omega) hm]
    linarith

theorem weighted (Q : ℕ) {i M : ℕ} (_hi : 3 ≤ i) (hm : i ≤ M) :
    ∑ k ∈ range M, step k * loss L Q i k ≤ variation L Q i + 2*(Q:ℝ) := by
  simp only [loss,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun n hn => single L (n := n) (M := M)
    (by have := mem_Ico.mp hn; omega) (by have := mem_Ico.mp hn; omega))).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro n hn
    exact mem_Ico.mpr ⟨(le_max_right _ _).trans (mem_Ico.mp hn).1,(mem_Ico.mp hn).2⟩
  · rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)

#print axioms nonneg
#print axioms prefix_eq
#print axioms history
#print axioms atom_sum
#print axioms single
#print axioms weighted
end GreenFixedDrift

