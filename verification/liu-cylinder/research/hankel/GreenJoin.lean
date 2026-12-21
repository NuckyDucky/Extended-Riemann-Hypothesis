import Mathlib

/-! Finite join algebra. The positive/negative mass convention matches
PrimeHorn.joinCost in MinimalCompositumPlanimeter. No analytic input. -/
namespace GreenJoin
open Finset

noncomputable def fee (a b : ℝ) : ℝ := (|a| + |b| - |a+b|) / 2

noncomputable def cost {ι : Type*} (s : Finset ι) (d : ι → ℝ) : ℝ :=
  ((∑ i ∈ s, |d i|) - |∑ i ∈ s, d i|) / 2

theorem fee_nonneg (a b : ℝ) : 0 ≤ fee a b :=
  div_nonneg (sub_nonneg.mpr (abs_add_le a b)) (by norm_num)

theorem fee_zero_iff (a b : ℝ) :
    fee a b = 0 ↔ (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  unfold fee
  constructor
  · intro h
    rcases le_total 0 (a+b) with hsum|hsum
    · rw [abs_of_nonneg hsum] at h
      left
      constructor <;> linarith [le_abs_self a, le_abs_self b, neg_le_abs a, neg_le_abs b]
    · rw [abs_of_nonpos hsum] at h
      right
      constructor <;> linarith [le_abs_self a, le_abs_self b, neg_le_abs a, neg_le_abs b]
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
      ring
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
      ring

/-- Store the smaller side first and the signed net second. -/
noncomputable def merge (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + y.1 + fee x.2 y.2, x.2 + y.2)

theorem merge_assoc (x y z : ℝ × ℝ) :
    merge (merge x y) z = merge x (merge y z) := by
  apply Prod.ext <;> simp only [merge, fee, add_assoc]
  ring

theorem smaller (p n : ℝ) : min p n = (p+n-|p-n|)/2 := by
  rcases le_total p n with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem merge_masses (p n q r : ℝ) :
    merge (min p n, p-n) (min q r, q-r) = (min (p+q) (n+r), p+q-(n+r)) := by
  apply Prod.ext <;> simp only [merge, fee, smaller, show p+q-(n+r) = p-n+(q-r) by ring]
  ring

variable {ι κ : Type*}

theorem cost_eq_join (s : Finset ι) (d : ι → ℝ) :
    cost s d = min (∑ i ∈ s, max (d i) 0) (∑ i ∈ s, max (-d i) 0) := by
  rw [smaller, ← sum_add_distrib, ← sum_sub_distrib]
  have plus (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
    rcases le_total 0 a with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  have minus (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  simp only [cost, plus, minus]

theorem block_min (s : Finset ι) (P N : ι → ℝ) :
    min (∑ i ∈ s, P i) (∑ i ∈ s, N i) =
      (∑ i ∈ s, min (P i) (N i)) + cost s (fun i => P i - N i) := by
  simp only [smaller, cost, ← sum_div, sum_sub_distrib, sum_add_distrib]
  ring

theorem regroup (s : Finset κ) (blocks : κ → Finset ι) (d : ι → ℝ)
    [DecidableEq ι] (disj : (s : Set κ).PairwiseDisjoint blocks) :
    cost (s.biUnion blocks) d =
      (∑ j ∈ s, cost (blocks j) d) + cost s (fun j => ∑ i ∈ blocks j, d i) := by
  simp only [cost, sum_biUnion disj, ← sum_div, sum_sub_distrib]
  ring

#print axioms fee_nonneg
#print axioms fee_zero_iff
#print axioms merge_assoc
#print axioms smaller
#print axioms merge_masses
#print axioms cost_eq_join
#print axioms block_min
#print axioms regroup
end GreenJoin
