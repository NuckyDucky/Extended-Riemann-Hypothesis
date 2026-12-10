import DirectDottieBridge
/-! Deliberate diagnostic, never a proof module or accepted object.
Let Lean expose the goal using the original interface. -/
open FieldTarget FieldTarget.Results PrimeHorn PrimeHorn.PrimePair
example (P : PlaceChoices) : ArtinPrimitiveRootsConjecture.DedekindZetaRH Discriminant23GaloisField := by
  apply sexticRH_of_pair_budget P
  unfold CofinalPairBudget
  intro κ hk hk'
  trace_state
  done
