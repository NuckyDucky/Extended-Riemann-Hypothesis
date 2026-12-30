import GreenSignEnvelope

noncomputable section
namespace GreenSignTurns
open Finset GreenPrimeTest GreenWaveCell GreenPreviousSigns

variable (u v : ℝ) (W : History)

def «prefix» (j : ℕ) :=
  ∑ k ∈ Ico ⌊Real.exp u⌋₊ j, m u v k * witness u v k

def jump (k : ℕ) := label W k - label W (k+1)

theorem ends : «prefix» u v ⌊Real.exp u⌋₊ = 0 ∧ «prefix» u v ⌈Real.exp v⌉₊ = 0 :=
  ⟨by simp [«prefix»], is_centered u v⟩

theorem by_parts (hv : u ≤ v) :
    R u v W = ∑ k ∈ s u v, «prefix» u v (k+1) * jump W k := by
  have hle : ⌊Real.exp u⌋₊ ≤ ⌈Real.exp v⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  let F := fun k => «prefix» u v k * label W k
  have hz : (∑ k ∈ s u v, (F (k+1) - F k)) = 0 := by
    rw [s, sum_Ico_eq_sub _ hle, sum_range_sub, sum_range_sub]
    simp only [F, (ends u v).1, (ends u v).2, zero_mul, sub_self]
  rw [GreenSignEnvelope.expand, ← sub_eq_zero, ← sum_sub_distrib, ← hz]
  refine sum_congr rfl fun k hk => ?_
  have hs : «prefix» u v (k+1) = «prefix» u v k + m u v k * witness u v k := by
    unfold «prefix»
    rw [sum_Ico_succ_top (mem_Ico.mp hk).1]
  dsimp only [F, jump]
  rw [hs]
  ring

variable (p : ℕ → Prop) [DecidablePred p]

theorem filtered (hv : u ≤ v)
    (hp : ∀ k ∈ s u v, label W k ≠ label W (k+1) → p (k+1)) :
    R u v W = ∑ k ∈ (s u v).filter (fun k => p (k+1)), «prefix» u v (k+1) * jump W k := by
  rw [by_parts u v W hv]
  symm
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  have he : label W k = label W (k+1) :=
    by_contra fun h => hn (mem_filter.mpr ⟨hk, hp k hk h⟩)
  rw [jump, he, sub_self, mul_zero]

theorem bound (hv : u ≤ v)
    (hp : ∀ k ∈ s u v, label W k ≠ label W (k+1) → p (k+1)) :
    |R u v W| ≤ 2 * ∑ k ∈ (s u v).filter (fun k => p (k+1)), |«prefix» u v (k+1)| := by
  rw [filtered u v W p hv hp, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h : |jump W k| ≤ 2 := by
    unfold jump label
    split_ifs <;> norm_num
  rw [abs_mul, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

#print axioms ends
#print axioms by_parts
#print axioms filtered
#print axioms bound
end GreenSignTurns
