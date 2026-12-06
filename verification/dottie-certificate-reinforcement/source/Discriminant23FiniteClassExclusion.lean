import DedekindDiscriminant23ThirtyOneCount

/-!
The existing complete class-factor census leaves no additional off-line
zeros in the sextic extension through height31. No quadratic-base RH is
used here. The count itself retains its genuine outer-strip supplier.
-/

namespace FieldTarget

/-- Away from the critical line, every field zero through height31 is
exactly a quadratic-base zero: the class factor contributes none. -/
theorem discriminant23_zero_iff_base_through_thirty_one_off_line {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (him : |w.im| ≤ 31)
    (hline : w.re ≠ 1 / 2) :
    mixedThetaContinuation Discriminant23GaloisField w = 0 ↔
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w = 0 := by
  constructor
  · intro hz
    rcases (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz with hb | hc
    · exact hb
    · exact False.elim (hline (discriminant23_character_line_through_thirty_one h0 h1 him hc))
  · intro hz
    exact (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mpr (.inl hz)

/-- The complete census permits no selected off-line class-factor zero. -/
theorem discriminant23_character_off_line_count_through_thirty_one_eq_zero :
    discriminant23CharacterCountingFunction.stripZeroCount 31
      (fun w => w.re ≠ 1 / 2) = 0 := by
  apply NonzeroEntireFunction.stripZeroCount_eq_zero_of_no_selection
  intro w hw hOff
  obtain ⟨h0, h1, him, hz⟩ :=
    (discriminant23CharacterCountingFunction.mem_stripZeros 31 w).mp hw
  exact hOff (discriminant23_character_line_through_thirty_one h0 h1 him hz)

/-- Counted with multiplicity, the extension adds no off-line zeros through31. -/
theorem discriminant23_off_line_count_through_thirty_one_eq_base :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31
      (fun w => w.re ≠ 1 / 2) =
    (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount 31
      (fun w => w.re ≠ 1 / 2) := by
  rw [discriminant23_stripZeroCount_eq_base_add_character,
    discriminant23_character_off_line_count_through_thirty_one_eq_zero,
    mul_zero, add_zero]

/-- Both total and critical-line counts increase by84. Their excess is
therefore inherited exactly from the quadratic base. -/
theorem discriminant23_count_excess_through_thirty_one_eq_base :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31 (fun _ => True) -
      (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31
        (fun w => w.re = 1 / 2) =
    (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount 31
        (fun _ => True) -
      (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount 31
        (fun w => w.re = 1 / 2) := by
  obtain ⟨hAll, hLine⟩ := discriminant23_field_counts_at_thirty_one_add_eighty_four
  rw [hAll, hLine]
  omega

#check @discriminant23_zero_iff_base_through_thirty_one_off_line
#check @discriminant23_character_off_line_count_through_thirty_one_eq_zero
#check @discriminant23_off_line_count_through_thirty_one_eq_base
#check @discriminant23_count_excess_through_thirty_one_eq_base
#print axioms discriminant23_zero_iff_base_through_thirty_one_off_line
#print axioms discriminant23_character_off_line_count_through_thirty_one_eq_zero
#print axioms discriminant23_off_line_count_through_thirty_one_eq_base
#print axioms discriminant23_count_excess_through_thirty_one_eq_base

end FieldTarget
