/- Scoped finite-count supplier for the Dottie certificate integration.
Original: validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ThirtyOneCount.lean
Commit: 388230f992d2b49255e26b648716bc497be9a781
Git blob: b8d9fc9976323e2e13b2fe0131a82c7acce4cfb2
Only downstream global-RH equivalence declarations and their inspection
commands are omitted. All retained declaration statements and proof bodies
are byte-for-byte original. See provenance.json for exact retained ranges.
Necessary analytic suppliers, including the seven-eighths nonvanishing
argument, remain in the import closure and are subject to the axiom gate.
-/

import DedekindDiscriminant23RightBandCount
import Gauss23RightHeightError
import Gauss23PreciseHeight28Values
import Gauss23PreciseHeight29Values
import Gauss23PreciseHeight30Values
import Gauss23PreciseHeight31Values

/-! Add three positive simple character zeros and their reflected partners in
the adjoining band from height 447/16 through 31. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DottieOriented.NativeSpectrum.MellinFixed
open scoped ComplexConjugate

private def cuts : Array ℤ := #[894, 897, 902, 907, 912, 916, 921, 926, 931, 936, 939,
  944, 946, 951, 956, 961, 966, 971, 976, 977, 982, 987, 992]

private def cut (k : ℕ) : ℤ := cuts.getD k 992

private noncomputable def height (k : ℕ) : ℝ := (cut k : ℝ) / 32

private def centers : Array ℕ := #[28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29,
  30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31]

private def center (k : ℕ) : ℕ := centers.getD k 31

private def covers : Array Gauss23RightCellCover := #[
  .nonvanishing (.splitReal 22 (.splitReal 19 (.leaf false true) (.leaf true true)) (.leaf true true)),
  .crossing true (.leaf true true) (.splitReal 24 (.leaf true true) (.leaf true true)),
  .nonvanishing (.splitReal 22 (.leaf false false) (.leaf false false)),
  .nonvanishing (.splitReal 22 (.leaf false false) (.leaf false false)),
  .nonvanishing (.leaf false false),
  .nonvanishing (.splitReal 22 (.leaf false false) (.leaf true false)),
  .crossing false (.leaf true false) (.splitReal 24 (.leaf true false) (.leaf true false)),
  .nonvanishing (.splitReal 22 (.leaf false true) (.leaf false true)),
  .nonvanishing (.splitReal 22 (.leaf false true) (.leaf false true)),
  .nonvanishing (.leaf false true),
  .nonvanishing (.splitReal 22 (.leaf false true) (.leaf false true)),
  .nonvanishing (.splitReal 22 (.leaf false true) (.leaf false true)),
  .crossing true (.leaf true true) (.leaf true true),
  .nonvanishing (.splitReal 22 (.leaf false false) (.leaf true true)),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.leaf false false),
  .nonvanishing (.splitReal 22 (.leaf false false) (.leaf true false))
]

private def cover (k : ℕ) : Gauss23RightCellCover := covers.getD k (.nonvanishing (.leaf false false))

private def values (m : ℕ) : ℕ → ComplexBox :=
  match m with
  | 28 => gauss23PreciseValues28
  | 29 => gauss23PreciseValues29
  | 30 => gauss23PreciseValues30
  | _ => gauss23PreciseValues31

private theorem values_contain (m : ℕ) (hm₀ : 28 ≤ m) (hm₁ : m ≤ 31) (j : ℕ) (hj : j ≤ 36) :
    ComplexBox.Contains (values m j) (gauss23CenteredCoeff false (m : ℝ) j) := by
  interval_cases m
  · exact gauss23_precise_values_at_28_contain j hj
  · exact gauss23_precise_values_at_29_contain j hj
  · exact gauss23_precise_values_at_30_contain j hj
  · exact gauss23_precise_values_at_31_contain j hj

private def checkCell (k : ℕ) : Bool :=
  (cover k).check 31 75 (values (center k)) (center k) (cut k) (cut (k + 1))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cells_checked (k : Fin 22) : checkCell k.val = true := by
  fin_cases k <;> decide +kernel

private theorem center_bounds (k : Fin 22) : 28 ≤ center k.val ∧ center k.val ≤ 31 := by
  fin_cases k <;> decide +kernel

private theorem cell_increment (k : ℕ) (hk : k < 22) :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement
      (height k) (height (k + 1)) (cover k).increment := by
  have hm := center_bounds ⟨k, hk⟩
  apply Gauss23RightCellCover.sound 31 75 (values (center k)) (center k)
    (values_contain _ hm.1 hm.2) (cut k) (cut (k + 1)) _ _ (cells_checked ⟨k, hk⟩)
  intro slope w hx ht hm'
  have h := gauss23_right_centeredTaylor_error_of_height_ceiling (T := 31) 24 8
    (by norm_num) (by norm_num) slope (center k : ℝ) hx.1 hx.2 ht hm'
  exact h.trans_le (by norm_num [gauss23RightErrorBudget, scale, Nat.factorial])

theorem discriminant23_strip_increment_to_thirty_one :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement (447 / 16) 31 3 := by
  have h := discriminant23CharacterCountingFunction.hasStripZeroIncrement_of_mesh height
    (fun k ↦ (cover k).increment) 22 cell_increment
  have hStart : height 0 = 447 / 16 := by norm_num [height, cut, cuts]
  have hEnd : height 22 = 31 := by norm_num [height, cut, cuts]
  have hCount : (∑ k ∈ Finset.range 22, (cover k).increment) = 3 := by decide +kernel
  simpa only [hStart, hEnd, hCount] using h

theorem discriminant23_character_counts_at_thirty_one :
    discriminant23CharacterCountingFunction.stripZeroCount 31 (fun _ ↦ True) = 42 ∧
      discriminant23CharacterCountingFunction.stripZeroCount 31 (fun w ↦ w.re = 1 / 2) = 42 := by
  have h := discriminant23_strip_increment_to_thirty_one
  constructor
  · rw [h _ (fun _ _ ↦ trivial), discriminant23_character_counts_at_447_div_16.1]
  · rw [h _ (fun _ e ↦ e), discriminant23_character_counts_at_447_div_16.2]

theorem discriminant23_character_line_through_thirty_one {w : ℂ}
    (hx₀ : 0 < w.re) (hx₁ : w.re < 1) (hy : |w.im| ≤ 31)
    (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 := by
  have hCount := discriminant23_character_counts_at_thirty_one
  exact (discriminant23CharacterCountingFunction.stripCounts_equal_iff 31).mp
    (hCount.1.trans hCount.2.symm) w hx₀ hx₁ hy hz

theorem discriminant23_field_counts_at_thirty_one_add_eighty_four :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31 (fun _ ↦ True) =
      (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount 31
        (fun _ ↦ True) + 84 ∧
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31
      (fun w ↦ w.re = 1 / 2) =
      (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount 31
        (fun w ↦ w.re = 1 / 2) + 84 := by
  have h := discriminant23_character_counts_at_thirty_one
  constructor
  · rw [discriminant23_stripZeroCount_eq_base_add_character, h.1]
  · rw [discriminant23_stripZeroCount_eq_base_add_character, h.2]

#check @discriminant23_strip_increment_to_thirty_one
#check @discriminant23_character_counts_at_thirty_one
#check @discriminant23_character_line_through_thirty_one
#check @discriminant23_field_counts_at_thirty_one_add_eighty_four
#print axioms discriminant23_strip_increment_to_thirty_one
#print axioms discriminant23_character_counts_at_thirty_one
#print axioms discriminant23_character_line_through_thirty_one
#print axioms discriminant23_field_counts_at_thirty_one_add_eighty_four

end FieldTarget
