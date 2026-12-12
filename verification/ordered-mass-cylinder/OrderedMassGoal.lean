import CylinderMassPulse
import CylinderPaintedMass
/-! Diagnostic only, never an accepted proof object. Try the actual original target
    with explicit window, cutoff and shifted allocation witnesses. -/
open FieldTarget FieldTarget.Results PrimeHorn PrimeHorn.PrimePair
example (P : PlaceChoices) : StripZerosOnLine discriminant23CharacterFold := by
  apply character_line_of_pair_budget P
  unfold CofinalPairBudget
  intro κ hk hk'
  trace_state
  done
