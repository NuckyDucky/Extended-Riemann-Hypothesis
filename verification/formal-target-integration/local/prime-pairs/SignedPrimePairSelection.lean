import SignedPrimePairVariation

/-! Which signed estimates suffice? Keeping all subsets of the same
window, with the same bound, recovers exactly the positive variation. -/
namespace FieldTarget.PrimePairs
open Finset
open scoped Classical
noncomputable section

def signedIncrement (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  12 * (k:ℝ) * (tauContrast f (k^2) - tauContrast f ((k-1)^2))

def selectedGain (f : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ k ∈ s, signedIncrement f k

theorem variation_as_positive_sum (f : ℕ → ℝ) (U V : ℝ) :
    upwardVariation f U V =
      ∑ k ∈ (cells U V).image blockIndex, max (signedIncrement f k) 0 := by
  refine sum_congr rfl fun k _ => ?_
  unfold signedIncrement upStep
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 12*(k:ℝ)),mul_zero]

theorem positive_selection (f : ℕ → ℝ) (U V : ℝ) :
    selectedGain f (((cells U V).image blockIndex).filter fun k => 0 < signedIncrement f k)
      = upwardVariation f U V := by
  rw [variation_as_positive_sum,selectedGain,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split
  next h => exact (max_eq_left h.le).symm
  next h => exact (max_eq_right (le_of_not_gt h)).symm

theorem selected_gain_le (f : ℕ → ℝ) {U V : ℝ} {s : Finset ℕ}
    (hs : s ⊆ (cells U V).image blockIndex) :
    selectedGain f s ≤ upwardVariation f U V := by
  rw [variation_as_positive_sum]
  refine le_trans (b := ∑ k ∈ s, max (signedIncrement f k) 0) ?_ ?_
  · exact sum_le_sum fun _ _ => le_max_left _ _
  · exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_right _ _

theorem variation_le_iff_selections (f : ℕ → ℝ) (U V B : ℝ) :
    upwardVariation f U V ≤ B ↔
    ∀ s ⊆ (cells U V).image blockIndex, selectedGain f s ≤ B := by
  constructor
  · exact fun h _ hs => (selected_gain_le f hs).trans h
  · intro h
    rw [← positive_selection]
    exact h _ (filter_subset _ _)

theorem budget_iff_same_window_selections (f : ℕ → ℝ) :
    VariationBudget f ↔ ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
      ∀ s ⊆ (cells U ((1+δ)*U)).image blockIndex, selectedGain f s ≤ Real.exp (κ*U) := by
  unfold VariationBudget
  simp only [variation_le_iff_selections]

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.variation_as_positive_sum
#print axioms FieldTarget.PrimePairs.positive_selection
#print axioms FieldTarget.PrimePairs.selected_gain_le
#print axioms FieldTarget.PrimePairs.variation_le_iff_selections
#print axioms FieldTarget.PrimePairs.budget_iff_same_window_selections
