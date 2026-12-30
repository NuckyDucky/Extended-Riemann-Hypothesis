import GreenWordWeight

/-! A single charge controls all signs in an ordered history, including
returns to the starting sign. The width is fixed in raw integer time. -/
noncomputable section
namespace GreenWordBudget
open Finset PrimeHorn PrimeHorn.AllRanks GreenWaveCell GreenRankCarry
open GreenWordWeight GreenSquareSampling

def travelCost (Q k : ℕ) : ℝ := ∑ i ∈ Ico (k+1-Q) (k+1), |increment i|
def fee (Q : ℕ) (u : ℝ) := 9 * Real.log 4 * Q / root ⌊Real.exp u⌋₊

theorem pos (Q k : ℕ) : 0 ≤ travelCost Q k := sum_nonneg fun _ _ => abs_nonneg _

variable (P : PlaceChoices)

include P in
theorem prefix_sum (Q n : ℕ) :
    ∑ k ∈ range n, travelCost Q k ≤ ((Q:ℝ) * (3 * Real.log 4)) * n := by
  have reindex (k : ℕ) (hk : k ∈ range n) :
      travelCost Q k = ∑ i ∈ range n, if k ∈ Ico i (i+Q) then |increment i| else 0 := by
    rw [travelCost,← sum_filter]
    congr 1
    ext i
    rw [mem_Ico,mem_filter,mem_range,mem_Ico]
    have he := mem_range.mp hk
    omega
  rw [sum_congr rfl reindex,sum_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (GreenWordTraffic.sharp P n) (Nat.cast_nonneg Q))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  have h : (range n).filter (fun k => k ∈ Ico i (i+Q)) ⊆ Ico i (i+Q) :=
    fun _ hk => (mem_filter.mp hk).2
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]

include P in
theorem history {Q k j : ℕ} (hj : j ≤ k+1) (hq : k+1-j ≤ Q) :
    |X k - Y j| ≤ travelCost Q k := by
  have e := GreenRankCarry.travel P hj
  rw [decode,decode] at e
  change Y (k+1) = Y j + ∑ i ∈ Ico j (k+1), increment i at e
  rw [next_score] at e
  rw [e,add_sub_cancel_left,travelCost]
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨by omega,b⟩

include P in
theorem integrated (Q : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ∑ k ∈ s u v, h u v k * travelCost Q k ≤ fee Q u := by
  let N := ⌊Real.exp u⌋₊
  let n := ⌈Real.exp v⌉₊
  have hn : 0 < N := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hN : N ≤ n := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  have ht : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ ∑ k ∈ s u v, cap N k * travelCost Q k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (clipped hu hk) (pos Q k)
    _ ≤ ∑ k ∈ range n, cap N k * travelCost Q k :=
      sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_range.mpr (mem_Ico.mp hk).2)
        (fun k _ _ => mul_nonneg (cap_nonneg hn k) (pos Q k))
    _ ≤ ((Q:ℝ) * (3 * Real.log 4)) * (∑ k ∈ range n, cap N k) :=
      abel (travelCost Q) (cap N) (cap_anti hn) (cap_nonneg hn) _ (prefix_sum P Q) n
    _ ≤ ((Q:ℝ) * (3 * Real.log 4)) * (3 / root N) :=
      mul_le_mul_of_nonneg_left (total hn hN) (by positivity)
    _ = _ := by unfold fee N; ring

theorem stride_root {u : ℝ} (hu : 0 ≤ u) : (stride u : ℝ) ≤ root ⌊Real.exp u⌋₊ := by
  apply Real.le_sqrt_of_sq_le
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (stride_le hu) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves,← Nat.cast_pow] at hh
  exact_mod_cast Nat.le_floor hh

theorem fixed {u : ℝ} (hu : 0 ≤ u) : fee (stride u) u ≤ 9 * Real.log 4 := by
  have hn : 0 < ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  rw [fee,div_le_iff₀ (root_pos hn)]
  exact mul_le_mul_of_nonneg_left (stride_root hu)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

include P in
theorem sampled (g : ℕ → ℕ) (hg : ∀ k, g k ≤ k) (Q : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : ∀ k ∈ s u v, k+1-g k ≤ Q) :
    ∑ k ∈ s u v, h u v k * |X k - Y (g k)| ≤ fee Q u := by
  refine le_trans ?_ (integrated P Q hu hv)
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (history P ((hg k).trans (Nat.le_succ k)) (hc k hk)) (h_nonneg _ _ _)

#print axioms pos
#print axioms prefix_sum
#print axioms history
#print axioms integrated
#print axioms stride_root
#print axioms fixed
#print axioms sampled
end GreenWordBudget
