/- Scoped finite-count supplier for the Dottie certificate integration.
Original: validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CountCertificate.lean
Commit: 388230f992d2b49255e26b648716bc497be9a781
Git blob: 081cd4cd0f84e5916e44e6e4e145f679ba68afb0
Only downstream global-RH equivalence declarations and their inspection
commands are omitted. All retained declaration statements and proof bodies
are byte-for-byte original. See provenance.json for exact retained ranges.
Necessary analytic suppliers, including the seven-eighths nonvanishing
argument, remain in the import closure and are subject to the axiom gate.
-/

import DedekindDiscriminant23ReadingCover
import DedekindDiscriminant23BelowCellSigns
import DedekindDiscriminant23SlopeCellSigns
import DedekindDiscriminant23AboveCellSigns

/-! The complete character count and its transfer to the field. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Through height 11/2, the complete and critical-line character counts are both two. -/
theorem discriminant23_character_counts_at_eleven_halves :
    discriminant23CharacterCountingFunction.stripZeroCount (11 / 2) (fun _ ↦ True) = 2 ∧
      discriminant23CharacterCountingFunction.stripZeroCount (11 / 2) (fun w ↦ w.re = 1 / 2) = 2 :=
  discriminant23_character_counts_of_integer_cells
    (discriminant23StoredReadingCoefficientBox false) (discriminant23StoredReadingCoefficientBox true)
    (discriminant23_storedReadingCoefficientBox_contains false)
    (discriminant23_storedReadingCoefficientBox_contains true)
    discriminant23_below_cell_signs discriminant23_slope_cell_signs discriminant23_above_cell_signs

/-- The squared character factor adds four to each quadratic-base count through height 11/2. -/
theorem discriminant23_field_counts_at_eleven_halves_add_four :
    (mixedThetaCountingFunction L23).stripZeroCount (11 / 2) (fun _ ↦ True) =
        (mixedThetaCountingFunction F23).stripZeroCount (11 / 2) (fun _ ↦ True) + 4 ∧
      (mixedThetaCountingFunction L23).stripZeroCount (11 / 2) (fun w ↦ w.re = 1 / 2) =
        (mixedThetaCountingFunction F23).stripZeroCount (11 / 2) (fun w ↦ w.re = 1 / 2) + 4 := by
  constructor
  · rw [discriminant23_stripZeroCount_eq_base_add_character,
      discriminant23_character_counts_at_eleven_halves.1]
  · rw [discriminant23_stripZeroCount_eq_base_add_character,
      discriminant23_character_counts_at_eleven_halves.2]

theorem discriminant23_character_zero_on_line_through_eleven_halves {w : ℂ}
    (hlo : 0 < w.re) (hhi : w.re < 1) (hT : |w.im| ≤ 11 / 2)
    (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 :=
  (discriminant23CharacterCountingFunction.stripCounts_equal_iff (11 / 2)).mp
    (discriminant23_character_counts_at_eleven_halves.1.trans
      discriminant23_character_counts_at_eleven_halves.2.symm) w hlo hhi hT hz

#check @discriminant23_character_counts_at_eleven_halves
#check @discriminant23_field_counts_at_eleven_halves_add_four
#print axioms discriminant23_character_counts_at_eleven_halves
#print axioms discriminant23_field_counts_at_eleven_halves_add_four
#print axioms discriminant23_character_zero_on_line_through_eleven_halves

end

end FieldTarget

