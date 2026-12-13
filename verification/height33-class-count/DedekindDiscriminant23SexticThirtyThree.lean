import DedekindDiscriminant23ThirtyThreeCount
import DirectAbelianScope

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex

/-- The class-factor census and the linked quadratic base locate every zero of
the actual sextic Dedekind continuation through absolute height 33. -/
theorem discriminant23_field_line_through_thirty_three {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (him : |w.im| ≤ 33)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) : w.re = 1 / 2 := by
  rcases (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz with hb | hc
  · exact (dedekindZetaRH_iff_strip
      (mixedThetaContinuation_isDedekind (discriminant23QuadraticSubfield : Type))).mp
      linked_discriminant23_base w h0 h1 hb
  · exact discriminant23_character_line_through_thirty_three h0 h1 him hc

theorem discriminant23_field_counts_equal_through_thirty_three :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 33 (fun _ => True) =
      (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 33
        (fun w => w.re = 1 / 2) := by
  apply ((mixedThetaCountingFunction Discriminant23GaloisField).stripCounts_equal_iff 33).mpr
  intro w h0 h1 him hz
  change mixedThetaEntireReading Discriminant23GaloisField w = 0 at hz
  exact discriminant23_field_line_through_thirty_three h0 h1 him
    ((mixedThetaEntireReading_zero_iff Discriminant23GaloisField w h0 h1).mp hz)

end FieldTarget

#print axioms FieldTarget.discriminant23_field_line_through_thirty_three
#print axioms FieldTarget.discriminant23_field_counts_equal_through_thirty_three
