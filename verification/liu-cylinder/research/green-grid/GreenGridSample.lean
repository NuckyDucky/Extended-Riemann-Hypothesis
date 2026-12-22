import GreenMixClasses

/-! Delayed rounding on a grid chosen after the mask. -/
noncomputable section
namespace GreenGrid
open Finset GreenMix GreenWaveCell
open scoped Classical

def count (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if i ∈ T then (1:ℝ) else 0

theorem count_step (T : Finset ℕ) (n : ℕ) :
    count T (n+1) = count T n + if n ∈ T then 1 else 0 := sum_range_succ _ _

theorem count_diff (T : Finset ℕ) {i j : ℕ} (h : i ≤ j) :
    count T i ≤ count T j ∧ count T j ≤ count T i + (j:ℝ) - i := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨le_rfl,by linarith⟩
  | succ n _ ih =>
    rw [count_step,Nat.cast_succ]
    split <;> constructor <;> linarith [ih.1,ih.2]

structure Grid (m : ℕ) (r : ℕ → ℕ) : Prop where
  mono : Monotone r
  left : ∀ n, r n ≤ n
  lag : ∀ n, n < r n + m

def tick (m j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n % m = j then n+1 else tick m j n

theorem ticks {m j : ℕ} (hj : j < m) : Grid m (tick m j) := by
  have le (n) : tick m j n ≤ n := by
    induction n with
    | zero => simp [tick]
    | succ n ih => rw [tick]; split <;> omega
  have hm : 0 < m := by omega
  have eq (n) : n - tick m j n ≤ (n+(m-1-j)) % m := by
    induction n with
    | zero => simp [tick]
    | succ n ih =>
      rw [tick]; split
      · simp
      · rename_i hn
        have hne : (n+(m-1-j)) % m + 1 < m := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show m-1-j < m by omega)]
          have ht := Nat.mod_lt n hm
          rcases lt_or_gt_of_ne hn with hl|hl
          · rw [Nat.mod_eq_of_lt (show n%m+(m-1-j) < m by omega)]
            omega
          · rw [Nat.mod_eq_sub_mod (show m ≤ n%m+(m-1-j) by omega),
              Nat.mod_eq_of_lt (show n%m+(m-1-j)-m < m by omega)]
            omega
        rw [show n+1+(m-1-j) = n+(m-1-j)+1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (show 1 < m by have := Nat.mod_lt n hm; omega),
          Nat.mod_eq_of_lt hne]
        omega
  refine ⟨monotone_nat_of_le_succ (fun n => ?_),le,fun n => ?_⟩
  · simp only [tick]; split <;> have := le n <;> omega
  · have := eq n
    have := Nat.mod_lt (n+(m-1-j)) hm
    omega

def samples (T : Finset ℕ) (p : ℝ) (r : ℕ → ℕ) (n : ℕ) :=
  ⌊p * count T (r n)⌋₊

theorem thin {m : ℕ} {r : ℕ → ℕ} (hr : Grid m r) {p : ℝ} (hp : 0 ≤ p)
    (hpm : p * m ≤ 1) {a b : ℝ} {T : Finset ℕ} (ha : 0 < a) (hf : Full a b T) (ht : T.Nonempty) :
    ∃ U, Full a b U ∧ (∀ i ∈ U, r (i+1) ≠ r i) ∧
      ∀ n, 0 ≤ p * count T n - count U n ∧ p * count T n - count U n ≤ 2 := by
  let v := samples T p r
  have nn (n : ℕ) : 0 ≤ p * count T n :=
    mul_nonneg hp (sum_nonneg fun _ _ => by split <;> norm_num)
  have close (n : ℕ) : (v n:ℝ) ≤ p * count T n ∧ p * count T n < (v n:ℝ)+2 := by
    obtain ⟨h,h'⟩ := count_diff T (hr.left n)
    have hw : count T n ≤ count T (r n) + m := by
      have hh : (n:ℝ) ≤ (r n:ℝ) + m := by exact_mod_cast (hr.lag n).le
      linarith
    have hl : (v n:ℝ) ≤ p * count T (r n) := Nat.floor_le (nn _)
    have hu : p * count T (r n) < (v n:ℝ)+1 := Nat.lt_floor_add_one _
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left h hp),
      by linarith only [mul_le_mul_of_nonneg_left hw hp,hpm,hu]⟩
  have step (n : ℕ) : v n ≤ v (n+1) ∧ v (n+1) ≤ v n + 1 := by
    have h := count_diff T (hr.mono (Nat.le_succ n))
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left h.1 hp),?_⟩
    have hw : count T (r (n+1)) ≤ count T (r n) + m := by
      have hh : (r (n+1):ℝ) ≤ (r n:ℝ) + m := by
        exact_mod_cast (hr.left (n+1)).trans (hr.lag n)
      linarith only [hh,h.2]
    have hl : (v (n+1):ℝ) ≤ p * count T (r (n+1)) := Nat.floor_le (nn _)
    have hu : p * count T (r n) < (v n:ℝ)+1 := Nat.lt_floor_add_one _
    have hh : (v (n+1):ℝ) < (v n:ℝ)+1+1 := by
      linarith only [mul_le_mul_of_nonneg_left hw hp,hpm,hu,hl]
    have : v (n+1) < v n+1+1 := by exact_mod_cast hh
    omega
  let N := T.max' ht + 1
  let U := (range N).filter fun i => v i < v (i+1)
  have between (i) (hi : i ∈ U) : T.min' ht ≤ i ∧ i ≤ T.max' ht := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp h1)⟩
    by_contra! he
    have hz : count T (i+1) = 0 := by
      refine sum_eq_zero fun j hj => ite_eq_right fun hj' => ?_
      have := T.min'_le j hj'
      have := mem_range.mp hj
      omega
    have h := (close (i+1)).1
    rw [hz,mul_zero] at h
    exact (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h2) : 0 < (v (i+1):ℝ)).not_ge h
  have he (n : ℕ) (hn : n ≤ N) : count U n = v n := by
    induction n with
    | zero =>
      have h0 : r 0 = 0 := Nat.eq_zero_of_le_zero (hr.left 0)
      simp only [v,samples,h0,count,range_zero,sum_empty,mul_zero,Nat.floor_zero,Nat.cast_zero]
    | succ n ih =>
      rw [count_step,ih (by omega)]
      have h : n ∈ range N := mem_range.mpr hn
      have hs := step n
      by_cases hlt : v n < v (n+1)
      · rw [ite_eq_left (show n ∈ U from mem_filter.mpr ⟨h,hlt⟩)]
        exact_mod_cast (show v n+1 = v (n+1) by omega)
      · rw [ite_eq_right (show n ∉ U from fun hu => hlt (mem_filter.mp hu).2),add_zero]
        exact_mod_cast (show v n = v (n+1) by omega)
  have frozen (V : Finset ℕ) (hv : ∀ i ∈ V, i < N) (n : ℕ) :
      count V n = count V (min n N) := by
    symm
    refine sum_subset (range_mono (min_le_left _ _)) fun i hi hn => ite_eq_right fun hm => ?_
    exact hn (mem_range.mpr (lt_min (mem_range.mp hi) (hv _ hm)))
  have hlo := hf.1 (T.min'_mem ht)
  have hhi := hf.1 (T.max'_mem ht)
  refine ⟨U,⟨fun i hi => ?_,fun i hi => ?_⟩,fun i hi h => ?_,fun n => ?_⟩
  · exact mem_Ico.mpr ⟨(mem_Ico.mp hlo).1.trans (between i hi).1,
      (between i hi).2.trans_lt (mem_Ico.mp hhi).2⟩
  · have hp0 : 0 < (T.min' ht:ℝ) := by
      by_cases h0 : T.min' ht = 0
      · have h1 := (hf.2 _ (T.min'_mem ht)).1
        rw [h0,Nat.cast_zero,Real.log_zero] at h1
        linarith
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact ⟨(hf.2 _ (T.min'_mem ht)).1.trans (Real.log_le_log hp0
      (Nat.cast_le.mpr (between i hi).1)), (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.succ_le_succ (between i hi).2))).trans (hf.2 _ (T.max'_mem ht)).2⟩
  · have hx := (mem_filter.mp hi).2
    simp [v,samples,h] at hx
  · rw [frozen T (fun i hi => Nat.lt_succ_of_le (T.le_max' i hi)),
      frozen U (fun _ hi => mem_range.mp (mem_filter.mp hi).1),he _ (min_le_right _ _)]
    exact ⟨sub_nonneg.mpr (close _).1,by linarith only [(close (min n N)).2]⟩

#print axioms ticks
#print axioms thin
end GreenGrid
