import DedekindDiscriminant23ThirtyTwoCount
import Gauss23Height32HiValues33
import Gauss23Height32HiValues32
import Gauss23RightHeightError

/-! Directed interval extension of the actual discriminant-23 class count. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DottieOriented.NativeSpectrum.MellinFixed

private def cuts : Array ℤ := #[1024, 1039, 1040, 1056]
private def cut (k : ℕ) : ℤ := cuts.getD k 1056
private noncomputable def height (k : ℕ) : ℝ := (cut k : ℝ) / 32
private def centers : Array ℕ := #[32, 32, 33]
private def center (k : ℕ) : ℕ := centers.getD k 33

private def covers : Array Gauss23RightCellCover := #[
  .crossing true (.splitImaginary 1031 (.leaf true true) (.splitImaginary 1035 (.leaf true true) (.leaf true true))) (.splitImaginary 1031 (.splitReal 24 (.splitImaginary 1027 (.leaf true true) (.leaf true true)) (.leaf true true)) (.splitReal 24 (.leaf false false) (.leaf false false))),
  .nonvanishing (.leaf false false),
  .nonvanishing (.splitImaginary 1048 (.splitReal 22 (.leaf false false) (.leaf false false)) (.splitReal 22 (.leaf false false) (.splitImaginary 1052 (.leaf false false) (.leaf false false))))
]

private def cover (k : ℕ) : Gauss23RightCellCover := covers.getD k (.nonvanishing (.leaf false false))

private def values (m : ℕ) : ℕ → ComplexBox :=
  if m = 32 then gauss23Height32HiValues32 else gauss23Height32HiValues33

private theorem values_contain (m : ℕ) (hm₀ : 32 ≤ m) (hm₁ : m ≤ 33) (j : ℕ) (hj : j ≤ 36) :
    ComplexBox.Contains (values m j) (gauss23CenteredCoeff false (m : ℝ) j) := by
  interval_cases m
  · simpa [values] using gauss23_height32_hi_values_at_32_contain j hj
  · simpa [values] using gauss23_height32_hi_values_at_33_contain j hj

private def checkCell (k : ℕ) : Bool :=
  (cover k).check 33 329 (values (center k)) (center k) (cut k) (cut (k + 1))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cells_checked (k : Fin 3) : checkCell k.val = true := by
  fin_cases k <;> decide +kernel

private theorem center_bounds (k : Fin 3) : 32 ≤ center k.val ∧ center k.val ≤ 33 := by
  fin_cases k <;> decide +kernel

private theorem cell_increment (k : ℕ) (hk : k < 3) :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement
      (height k) (height (k + 1)) (cover k).increment := by
  have hm := center_bounds ⟨k, hk⟩
  apply Gauss23RightCellCover.sound 33 329 (values (center k)) (center k)
    (values_contain _ hm.1 hm.2) (cut k) (cut (k + 1)) _ _ (cells_checked ⟨k, hk⟩)
  intro slope w hx ht hnear
  have h := gauss23_right_centeredTaylor_error_of_height_ceiling (T := 33) 26 9
    (by norm_num) (by norm_num) slope (center k : ℝ) hx.1 hx.2 ht hnear
  exact h.trans_le (by norm_num [gauss23RightErrorBudget, scale, Nat.factorial])

theorem discriminant23_strip_increment_to_thirty_three :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement 32 33 1 := by
  have h := discriminant23CharacterCountingFunction.hasStripZeroIncrement_of_mesh height
    (fun k ↦ (cover k).increment) 3 cell_increment
  have hStart : height 0 = 32 := by norm_num [height, cut, cuts]
  have hEnd : height 3 = 33 := by norm_num [height, cut, cuts]
  have hCount : (∑ k ∈ Finset.range 3, (cover k).increment) = 1 := by decide +kernel
  simpa only [hStart, hEnd, hCount] using h

theorem discriminant23_character_counts_at_thirty_three :
    discriminant23CharacterCountingFunction.stripZeroCount 33 (fun _ ↦ True) = 46 ∧
      discriminant23CharacterCountingFunction.stripZeroCount 33 (fun w ↦ w.re = 1 / 2) = 46 := by
  have h := discriminant23_strip_increment_to_thirty_three
  constructor
  · rw [h _ (fun _ _ ↦ trivial), discriminant23_character_counts_at_thirty_two.1]
  · rw [h _ (fun _ e ↦ e), discriminant23_character_counts_at_thirty_two.2]

theorem discriminant23_character_line_through_thirty_three {w : ℂ}
    (hx₀ : 0 < w.re) (hx₁ : w.re < 1) (hy : |w.im| ≤ 33)
    (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 := by
  have hCount := discriminant23_character_counts_at_thirty_three
  exact (discriminant23CharacterCountingFunction.stripCounts_equal_iff 33).mp
    (hCount.1.trans hCount.2.symm) w hx₀ hx₁ hy hz

end FieldTarget

#print axioms FieldTarget.discriminant23_strip_increment_to_thirty_three
#print axioms FieldTarget.discriminant23_character_counts_at_thirty_three
#print axioms FieldTarget.discriminant23_character_line_through_thirty_three
