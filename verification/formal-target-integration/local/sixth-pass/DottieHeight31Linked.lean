import DottieHeight31Reinforcement
import Discriminant23FiniteClassExclusion

/-! The finite character census and the linked quadratic base yield the
full-strip statement, not just a right-side disk statement. -/
namespace FieldTarget.SixthPass

open ArtinPrimitiveRootsConjecture Complex

theorem discriminant23_field_line_through_thirty_one {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (him : |w.im| ≤ 31)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) :
    w.re = 1 / 2 := by
  rcases (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz with hBase | hChar
  · exact (dedekindZetaRH_iff_strip
      (mixedThetaContinuation_isDedekind (discriminant23QuadraticSubfield : Type))).mp
      linked_discriminant23_base w h0 h1 hBase
  · exact discriminant23_character_line_through_thirty_one h0 h1 him hChar

theorem discriminant23_field_counts_equal_through_thirty_one :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31 (fun _ => True) =
      (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount 31
        (fun w => w.re = 1 / 2) := by
  apply ((mixedThetaCountingFunction Discriminant23GaloisField).stripCounts_equal_iff 31).mpr
  intro w h0 h1 him hz
  change mixedThetaEntireReading Discriminant23GaloisField w = 0 at hz
  exact discriminant23_field_line_through_thirty_one h0 h1 him
    ((mixedThetaEntireReading_zero_iff Discriminant23GaloisField w h0 h1).mp hz)

#check @discriminant23_field_line_through_thirty_one
#check @discriminant23_field_counts_equal_through_thirty_one
#print axioms discriminant23_field_line_through_thirty_one
#print axioms discriminant23_field_counts_equal_through_thirty_one
end FieldTarget.SixthPass
