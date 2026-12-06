/- Scoped finite-count supplier for the Dottie certificate integration.
Original: validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23SevenEighths.lean
Commit: 388230f992d2b49255e26b648716bc497be9a781
Git blob: 88ed7fb3b213b53ddc1472e806d29437f6fb7875
Only downstream global-RH equivalence declarations and their inspection
commands are omitted. All retained declaration statements and proof bodies
are byte-for-byte original. See provenance.json for exact retained ranges.
Necessary analytic suppliers, including the seven-eighths nonvanishing
argument, remain in the import closure and are subject to the axiom gate.
-/

import DedekindDiscriminant23NineteenHalvesBand
import DedekindSevenEighthsCoverage

namespace FieldTarget

open ArtinPrimitiveRootsConjecture

local notation "L23" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)

theorem discriminant23_character_ne_zero_above_seven_eighths {w : ℂ}
    (hlo : 7 / 8 < w.re) (hhi : w.re < 1) : discriminant23CharacterFold w ≠ 0 := by
  intro hz
  have h₀ : 0 < w.re := by linarith only [hlo]
  exact mixedThetaContinuation_ne_zero_above_seven_eighths L23 hlo hhi
    ((discriminant23_dedekind_zero_iff_base_or_character w h₀ hhi).mpr (.inr hz))

#check @discriminant23_character_ne_zero_above_seven_eighths
#print axioms discriminant23_character_ne_zero_above_seven_eighths

end FieldTarget
