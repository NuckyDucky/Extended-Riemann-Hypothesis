import GreenGridTraffic

/-! Deterministic sampling of the positive part, with a discrepancy
uniform in the upper cutoff. -/
noncomputable section
namespace GreenGrid
open Finset GreenWaveCell FieldTarget GreenFixedMotion GreenWordWeight GreenFieldEnergy
open scoped Classical

def err (n i : ℕ) : ℝ := (if i%n = 0 then 1 else 0) - 1/(n:ℝ)

theorem residual {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ i ∈ range k, err n i) =
      if k%n = 0 then 0 else 1 - (k%n : ℕ)/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,err,show (k+1)%n = (k%n+1)%n by simp]
    have hmod := Nat.mod_lt k hn
    rcases (show k%n+1 ≤ n by omega).eq_or_lt with he|he
    · rw [he,Nat.mod_self,ite_eq_left rfl]
      by_cases hh : k%n = 0
      · have : n = 1 := by omega
        rw [ite_eq_left hh,ite_eq_left hh,this]
        norm_num
      · have ht : ((k%n:ℕ):ℝ) + 1 = n := by exact_mod_cast he
        rw [ite_eq_right hh,ite_eq_right hh]
        field_simp
        linarith
    · rw [Nat.mod_eq_of_lt he,ite_eq_right (by omega : k%n+1 ≠ 0),Nat.cast_succ]
      by_cases hh : k%n = 0
      · simp [hh]
      · rw [ite_eq_right hh,ite_eq_right hh]
        ring

theorem discrepancy {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 ≤ ∑ i ∈ range k, err n i ∧ (∑ i ∈ range k, err n i) ≤ 2 := by
  rw [residual hn]
  split
  · norm_num
  · have h : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh : ((k%n:ℕ):ℝ) < n := by exact_mod_cast Nat.mod_lt k hn
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hh.le h.le), by
      linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) (k%n)) h.le]⟩

def rise (L : Type) [Field L] [NumberField L] (i : ℕ) :=
  max (∑ j ∈ range (i+1), inc L j) 0 - max (∑ j ∈ range i, inc L j) 0

theorem rise_sum (L : Type) [Field L] [NumberField L] (i : ℕ) :
    max (centeredSplitPrimeCellScore L i) 0 = ∑ j ∈ range (i+1), rise L j := by
  rw [score]
  unfold rise
  rw [sum_range_sub (fun k => max (∑ j ∈ range k, inc L j) 0)]
  simp

theorem rise_traffic (L : Type) [Field L] [NumberField L] (n : ℕ) :
    (∑ i ∈ range n, |rise L i|) ≤ rate L * n := by
  refine le_trans (sum_le_sum ?_) (traffic L n)
  intro i _
  unfold rise
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [sum_range_succ,add_sub_cancel_left]

theorem positive_move (L : Type) [Field L] [NumberField L] {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ ∑ i ∈ range n, d i ∧ (∑ i ∈ range n, d i) ≤ 2)
    {N M : ℕ} (hN : 0 < N) (hm : N ≤ M) :
    |∑ i ∈ range M, cap N i * d i * max (centeredSplitPrimeCellScore L i) 0| ≤
      6 * rate L / root N := by
  have eq (i : ℕ) (hi : i ∈ range M) :
      cap N i * d i * max (centeredSplitPrimeCellScore L i) 0 =
      ∑ j ∈ range M, if j ≤ i then cap N i * d i * rise L j else 0 := by
    rw [rise_sum,← sum_filter,show (range M).filter (fun j => j ≤ i) = range (i+1) by
      ext j
      simp only [mem_filter,mem_range]
      have := mem_range.mp hi
      omega,mul_sum]
  rw [sum_congr rfl eq,sum_comm]
  have h := rate_pos L
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ j ∈ range M, 2 * (cap N j * |rise L j|)) (sum_le_sum ?_) ?_)
  · intro j hj
    rw [← sum_filter,show (range M).filter (fun i => j ≤ i) = Ico j M by
      ext i; simp [and_comm],← sum_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_bound (cap_anti hN) (cap_nonneg hN) hd
      (mem_range.mp hj).le) (abs_nonneg _)
  · rw [← mul_sum]
    have e := (abel (fun i => |rise L i|) (cap N) (cap_anti hN) (cap_nonneg hN)
      _ (rise_traffic L) M).trans (mul_le_mul_of_nonneg_left (GreenWordWeight.total hN hm) h.le)
    exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def price (L : Type) [Field L] [NumberField L] (n M : ℕ) :=
  ∑ i ∈ (Ico n M).filter (fun i => i%n = 0),
    width i * max (centeredSplitPrimeCellScore L i) 0

theorem sample_error (L : Type) [Field L] [NumberField L] {n M : ℕ}
    (hn : 0 < n) (hm : n ≤ M) :
    |price L n M - pos (centeredSplitPrimeCellScore L) (Real.log n) (Real.log M) / n| ≤
      12 * rate L / root n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (M:ℝ) := Nat.cast_pos.mpr (hn.trans_le hm)
  have ha : 0 ≤ Real.log (n:ℝ) := Real.log_natCast_nonneg _
  have eq : s (Real.log n) (Real.log M) = Ico n M := by
    rw [s,Real.exp_log hn',Real.exp_log hm',Nat.floor_natCast,Nat.ceil_natCast]
  have hf : GreenMix.Full (Real.log n) (Real.log M) (Ico n M) := by
    refine ⟨eq.symm.subset,fun i hi => ?_⟩
    obtain ⟨hi,hj⟩ := mem_Ico.mp hi
    exact ⟨Real.log_le_log hn' (Nat.cast_le.mpr hi),
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hj)⟩
  let f := fun i => max (centeredSplitPrimeCellScore L i) 0
  have hs : pos (centeredSplitPrimeCellScore L) (Real.log n) (Real.log M) =
      ∑ i ∈ Ico n M, width i * f i := by
    rw [pos,cell_price,eq]
    refine sum_congr rfl fun i hi => ?_
    rw [full_weight ha hf hi,Real.exp_log hn',Nat.floor_natCast,cap,max_eq_right (mem_Ico.mp hi).1,
      show width i * f i = max (width i * centeredSplitPrimeCellScore L i) 0 by
        have hx := cap_nonneg hn i
        rw [cap,max_eq_right (mem_Ico.mp hi).1] at hx
        unfold f
        rw [mul_max_of_nonneg _ _ hx,mul_zero]]
  let g := fun i => cap n i * err n i * f i
  have hdiff : price L n M - (∑ i ∈ Ico n M, width i * f i) / n = ∑ i ∈ Ico n M, g i := by
    rw [price,sum_filter,sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold g f err
    rw [cap,max_eq_right (mem_Ico.mp hi).1]
    split <;> ring
  rw [hs,hdiff,sum_Ico_eq_sub _ hm]
  refine (abs_sub _ _).trans ?_
  have e (k) (hk : n ≤ k) : |∑ i ∈ range k, g i| ≤ 6 * rate L / root n :=
    positive_move L (discrepancy hn) hn hk
  exact (add_le_add (e _ hm) (e _ le_rfl)).trans_eq (by ring)

#print axioms residual
#print axioms discrepancy
#print axioms rise_sum
#print axioms rise_traffic
#print axioms positive_move
#print axioms sample_error
end GreenGrid
