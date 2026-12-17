import CylinderRankPaint

/-! Exact budgets for the historical windows. One window has to pass
every subset test simultaneously. There is no exchange of the subset
quantifier with the choice of window. -/
noncomputable section
namespace FieldTarget.RankPaint
open DyadicPrimeWindow Finset PaintBlock
open scoped Classical

theorem sum_max_iff {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (E : ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * max (x i - y i) 0) ≤ E ↔
      ∀ t ⊆ s, (∑ i ∈ t, w i * x i) ≤ E + ∑ i ∈ t, w i * y i := by
  have he (t : Finset ι) :
      (∑ i ∈ t, w i * x i) - ∑ i ∈ t, w i * y i = ∑ i ∈ t, w i * (x i - y i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  constructor
  · intro h t ht
    rw [← sub_le_iff_le_add,he]
    calc
      _ ≤ ∑ i ∈ t, w i * max (x i - y i) 0 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
      _ ≤ ∑ i ∈ s, w i * max (x i - y i) 0 :=
        sum_le_sum_of_subset_of_nonneg ht fun i _ _ => mul_nonneg (hw i) (le_max_right _ _)
      _ ≤ E := h
  · intro h
    have h' := h (s.filter (fun i => y i ≤ x i)) (filter_subset _ _)
    rw [← sub_le_iff_le_add,he,sum_filter] at h'
    apply le_trans (le_of_eq _) h'
    refine sum_congr rfl fun i _ => ?_
    split
    · next hxy => rw [max_eq_left (sub_nonneg.mpr hxy)]
    · next hxy => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hxy)),mul_zero]

variable (L : Type*) [Field L] [NumberField L]

theorem window_iff (U V E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔
      ∀ S ⊆ cells U V, (∑ m ∈ S, cellWidth U V m * count m) ≤
        E + ∑ m ∈ S, cellWidth U V m * mass L m := by
  rw [fieldGreenRankArea_eq,area_weighted]
  exact sum_max_iff (cells U V) _ count (mass L) E (cellWidth_nonneg U V)

/-- Exactly the inner quantifiers in AllFieldGreenRanks, for a fixed L. -/
def Cofinal : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    fieldGreenRankArea L U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem cofinal_iff_subsets : Cofinal L ↔
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
      ∀ S ⊆ cells U ((1+δ)*U),
        (∑ m ∈ S, cellWidth U ((1+δ)*U) m * count m) ≤
          Real.exp (κ*U) + ∑ m ∈ S, cellWidth U ((1+δ)*U) m * mass L m := by
  simp only [Cofinal,window_iff]

theorem cofinal_iff_first : Cofinal L ↔
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
      (∑ m ∈ cells U ((1+δ)*U),
        cellWidth U ((1+δ)*U) m * (X L m 0 * Y L m 0 / 16)) ≤ Real.exp (κ*U) := by
  simp only [Cofinal,area]

theorem cofinal_iff_gap : Cofinal L ↔
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
      (∑ m ∈ cells U ((1+δ)*U), cellWidth U ((1+δ)*U) m *
        max ((matched (X L m) (Y L m) - independent (X L m) (Y L m))/2) 0) ≤
          Real.exp (κ*U) := by
  simp only [Cofinal,area_gap]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms window_iff
#print axioms cofinal_iff_subsets
#print axioms cofinal_iff_first
#print axioms cofinal_iff_gap
