import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

/-!
For closed intervals the left event has already occurred at the left
endpoint, while the right event occurs strictly after the right endpoint.
This also distinguishes the single active instant of a singleton interval.
-/

namespace FieldTarget.ShiftRank

open Finset

/-- One representative shift for each attained endpoint count suffices
to recover all the interval indicators simultaneously. -/
theorem representatives {ι : Type*} (I : Finset ι) (L R : ι → ℝ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * I.card + 1 ∧
      ∀ t : ℝ, ∃ y ∈ T, ∀ i ∈ I,
        (L i ≤ t ∧ t ≤ R i ↔ L i ≤ y ∧ y ≤ R i) := by
  classical
  let started (t : ℝ) := I.filter fun i => L i ≤ t
  let ended (t : ℝ) := I.filter fun i => R i < t
  let code (t : ℝ) := (started t).card + (ended t).card
  have ordered (a b : ℝ) (hab : a ≤ b) (hc : code a = code b) :
      started a = started b ∧ ended a = ended b := by
    have hs : started a ⊆ started b := by
      intro i hi
      obtain ⟨hI, h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hI, le_trans h hab⟩
    have he : ended a ⊆ ended b := by
      intro i hi
      obtain ⟨hI, h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hI, lt_of_lt_of_le h hab⟩
    have hsc := card_le_card hs
    have hec := card_le_card he
    unfold code at hc
    exact ⟨eq_of_subset_of_card_le hs (by omega), eq_of_subset_of_card_le he (by omega)⟩
  have pick (n : ℕ) : ∃ y : ℝ, ∀ t : ℝ, code t = n → code t = code y := by
    by_cases h : ∃ t, code t = n
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ ht => ht.trans hy.symm⟩
    · exact ⟨0, fun t ht => (h ⟨t, ht⟩).elim⟩
  let rep (n : ℕ) := Classical.choose (pick n)
  refine ⟨(range (2 * I.card + 1)).image rep, card_image_le.trans (card_range _).le, ?_⟩
  intro t
  have ht : code t < 2 * I.card + 1 := by
    have hs : (started t).card ≤ I.card := card_filter_le _ _
    have he : (ended t).card ≤ I.card := card_filter_le _ _
    unfold code
    omega
  let y := rep (code t)
  refine ⟨y, mem_image.mpr ⟨code t, mem_range.mpr ht, rfl⟩, ?_⟩
  have hc : code t = code y := Classical.choose_spec (pick (code t)) t rfl
  have same : started t = started y ∧ ended t = ended y := by
    rcases le_total t y with h | h
    · exact ordered t y h hc
    · obtain ⟨hs, he⟩ := ordered y t h hc.symm
      exact ⟨hs.symm, he.symm⟩
  intro i hi
  have h : (i ∈ started t ∧ i ∉ ended t) ↔ (i ∈ started y ∧ i ∉ ended y) := by
    rw [same.1, same.2]
  simpa [started, ended, hi] using h

end FieldTarget.ShiftRank

#print axioms FieldTarget.ShiftRank.representatives
