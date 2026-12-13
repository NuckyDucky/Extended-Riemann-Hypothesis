import ChannelBudget
import TraceWindow

namespace CylinderBand.Twelve

open ArtinPrimitiveRootsConjecture
open FieldTarget FieldTarget.PrimePairs
open FieldTarget.MinimalCompositum
open PrimeHorn Real Set MeasureTheory CylinderBand.Order

noncomputable section

/-- The required trace estimate along cofinal windows at each admissible radius parameter. -/
def TracePowerBudget (P : PlaceChoices) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/1000 → ∀ t : ℝ, ∃ T ≥ t,
    let a := T-2*radius T δ
    let b := T+2*radius T δ+1
    (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ exp (2*δ*T)

/-- The cofinal trace estimate suffices for both fields in the fixed tower. -/
theorem tower_of_tracePower (P : PlaceChoices) (h : TracePowerBudget P) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  ChannelDyadic.tower_of_restricted_cylinder P (cofinal_dyadicHead_of_tracePower P h)

/-- Failure of the fixed-tower conclusion forces strict trace excess on every
sufficiently late window for one admissible radius parameter. -/
theorem persistent_trace_excess (P : PlaceChoices)
    (hbad : ¬ (DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/1000 ∧ ∃ t : ℝ, ∀ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+1
      exp (2*δ*T) < ∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x := by
  by_contra hn
  apply hbad
  apply tower_of_tracePower
  intro δ hd hd' t
  by_contra h
  refine hn ⟨δ, hd, hd', t, fun T hT => lt_of_not_ge ?_⟩
  exact fun hE => h ⟨T, hT, hE⟩

end

end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.tower_of_tracePower
#print axioms CylinderBand.Twelve.persistent_trace_excess
