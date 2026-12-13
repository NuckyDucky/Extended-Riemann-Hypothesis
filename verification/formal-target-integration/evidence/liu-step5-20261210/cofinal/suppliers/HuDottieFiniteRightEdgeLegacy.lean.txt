import HuDottieFiniteConditionalLegacy
import HeckeSevenEighthsSolution
import DedekindDiscriminant23DottieReading

/-! Windows legacy import adaptation of the original right-edge consumer. The theorem statements and proofs are unchanged. -/

/-! Proof-bearing instantiation. The exported theorem types agree with the
original seven-eighths transfer and the finite character supplier. This module
does not claim the broader ray-class interface or the complete height-31 count.
The character proof body is the original source-preserving scoped proof. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex

theorem mixedThetaContinuation_ne_zero_above_seven_eighths
    (K : Type) [Field K] [NumberField K] {w : ℂ}
    (hlo : 7 / 8 < w.re) (hhi : w.re < 1) : mixedThetaContinuation K w ≠ 0 :=
  mixedThetaContinuation_ne_zero_of_HuStatement HeckeSevenEighths.heckeL_zeroFree K hlo hhi

local notation "L23" => Discriminant23GaloisField

theorem discriminant23_character_ne_zero_above_seven_eighths {w : ℂ}
    (hlo : 7 / 8 < w.re) (hhi : w.re < 1) : discriminant23CharacterFold w ≠ 0 := by
  intro hz
  have h₀ : 0 < w.re := by linarith only [hlo]
  exact mixedThetaContinuation_ne_zero_above_seven_eighths L23 hlo hhi
    ((discriminant23_dedekind_zero_iff_base_or_character w h₀ hhi).mpr (.inr hz))

end FieldTarget

#check @FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths
#check @FieldTarget.discriminant23_character_ne_zero_above_seven_eighths
#print axioms FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths
#print axioms FieldTarget.discriminant23_character_ne_zero_above_seven_eighths
