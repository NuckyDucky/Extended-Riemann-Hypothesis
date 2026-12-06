/- Scoped finite-count supplier for the Dottie certificate integration.
Original: validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23RightBandCount.lean
Commit: 388230f992d2b49255e26b648716bc497be9a781
Git blob: d065b2314f368690f1ae05ddc5f72681609c7df1
Only downstream global-RH equivalence declarations and their inspection
commands are omitted. All retained declaration statements and proof bodies
are byte-for-byte original. See provenance.json for exact retained ranges.
Necessary analytic suppliers, including the seven-eighths nonvanishing
argument, remain in the import closure and are subject to the axiom gate.
-/

import DedekindDiscriminant23TwentyCount
import Gauss23Height20RightCover
import Gauss23Height21Values
import Gauss23Height21RightCover
import Gauss23Height22Values
import Gauss23Height22RightCover
import Gauss23Height23Values
import Gauss23Height23RightCover
import Gauss23Height24Values
import Gauss23Height24RightCover
import Gauss23Height25Values
import Gauss23Height25RightCover
import Gauss23Height26Values
import Gauss23Height26RightCover
import Gauss23Height27Values
import Gauss23Height27RightCover
import Gauss23Height28Values
import Gauss23Height28RightCover

/-! The next 126 cells add seven reflected pairs to the exact height-20 count. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Finset DottieOriented.NativeSpectrum.MellinFixed

noncomputable section

private def certifiedIncrement (k : ℕ) : Prop :=
  discriminant23CharacterCountingFunction.HasStripZeroIncrement
    (gauss23RightHeight k) (gauss23RightHeight (k + 1)) (gauss23RightCover k).increment

private theorem right_increments (k : ℕ) (hk : k < 126) : certifiedIncrement k := by
  have hSegment (m start len : ℕ)
      (hValue : ∀ j ≤ 36, ComplexBox.Contains (gauss23RightValue m j)
          (gauss23CenteredCoeff false (m : ℝ) j))
      (hC : ∀ j : Fin len, gauss23RightCheck m (start + j.val) = true)
      (hlo : start ≤ k) (hhi : k < start + len) : certifiedIncrement k := by
    let j : Fin len := ⟨k - start, by omega⟩
    have hEq : start + j.val = k := by dsimp only [j]; omega
    exact hEq ▸ (gauss23_right_segment_of_checks m start len hValue hC j :
      certifiedIncrement (start + j.val))
  by_cases h20 : k < 8
  · exact hSegment 20 0 8 gauss23_right_values_at_20_contain gauss23_right_checks_at_20 (by omega) h20
  by_cases h21 : k < 24
  · exact hSegment 21 8 16 gauss23_right_values_at_21_contain gauss23_right_checks_at_21 (by omega) h21
  by_cases h22 : k < 40
  · exact hSegment 22 24 16 gauss23_right_values_at_22_contain gauss23_right_checks_at_22 (by omega) h22
  by_cases h23 : k < 56
  · exact hSegment 23 40 16 gauss23_right_values_at_23_contain gauss23_right_checks_at_23 (by omega) h23
  by_cases h24 : k < 72
  · exact hSegment 24 56 16 gauss23_right_values_at_24_contain gauss23_right_checks_at_24 (by omega) h24
  by_cases h25 : k < 88
  · exact hSegment 25 72 16 gauss23_right_values_at_25_contain gauss23_right_checks_at_25 (by omega) h25
  by_cases h26 : k < 104
  · exact hSegment 26 88 16 gauss23_right_values_at_26_contain gauss23_right_checks_at_26 (by omega) h26
  by_cases h27 : k < 119
  · exact hSegment 27 104 15 gauss23_right_values_at_27_contain gauss23_right_checks_at_27 (by omega) h27
  exact hSegment 28 119 7 gauss23_right_values_at_28_contain gauss23_right_checks_at_28 (by omega) hk

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem right_crossings_count :
    (∑ k ∈ Finset.range 126, (gauss23RightCover k).increment) = 7 := by
  decide +kernel

theorem discriminant23_strip_increment_to_447_div_16 :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement 20 (447 / 16) 7 := by
  have h := discriminant23CharacterCountingFunction.hasStripZeroIncrement_of_mesh gauss23RightHeight
    (fun k ↦ (gauss23RightCover k).increment) 126 right_increments
  simpa only [right_crossings_count,
    show gauss23RightHeight 0 = 20 by norm_num [gauss23RightHeight, gauss23RightCut, gauss23RightOrdinal],
    show gauss23RightHeight 126 = 447 / 16 by norm_num [gauss23RightHeight, gauss23RightCut, gauss23RightOrdinal]]
    using h

theorem discriminant23_character_counts_at_447_div_16 :
    discriminant23CharacterCountingFunction.stripZeroCount (447 / 16) (fun _ ↦ True) = 36 ∧
      discriminant23CharacterCountingFunction.stripZeroCount (447 / 16) (fun w ↦ w.re = 1 / 2) = 36 := by
  have h := discriminant23_strip_increment_to_447_div_16
  constructor
  · rw [h _ (fun _ _ ↦ trivial), discriminant23_character_counts_at_twenty.1]
  · rw [h _ (fun _ e ↦ e), discriminant23_character_counts_at_twenty.2]

theorem discriminant23_character_line_through_447_div_16 {w : ℂ}
    (hx₀ : 0 < w.re) (hx₁ : w.re < 1) (hy : |w.im| ≤ 447 / 16)
    (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 := by
  have hCount := discriminant23_character_counts_at_447_div_16
  exact (discriminant23CharacterCountingFunction.stripCounts_equal_iff (447 / 16)).mp
    (hCount.1.trans hCount.2.symm) w hx₀ hx₁ hy hz

theorem discriminant23_field_counts_at_447_div_16_add_seventy_two :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount (447 / 16) (fun _ ↦ True) =
      (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount (447 / 16)
        (fun _ ↦ True) + 72 ∧
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount (447 / 16)
      (fun w ↦ w.re = 1 / 2) =
      (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount (447 / 16)
        (fun w ↦ w.re = 1 / 2) + 72 := by
  have h := discriminant23_character_counts_at_447_div_16
  constructor
  · rw [discriminant23_stripZeroCount_eq_base_add_character, h.1]
  · rw [discriminant23_stripZeroCount_eq_base_add_character, h.2]

#check @discriminant23_character_counts_at_447_div_16
#check @discriminant23_field_counts_at_447_div_16_add_seventy_two
#print axioms discriminant23_strip_increment_to_447_div_16
#print axioms discriminant23_character_counts_at_447_div_16
#print axioms discriminant23_character_line_through_447_div_16
#print axioms discriminant23_field_counts_at_447_div_16_add_seventy_two

end

end FieldTarget
