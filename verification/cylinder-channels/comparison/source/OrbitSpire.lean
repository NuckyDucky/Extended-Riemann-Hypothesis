import OrbitCap
import CylinderERH

/-!
# Supplying the upper-cylinder estimate directly from the raw cap

The observation and determinant maps are unchanged. Only the source of
the prime inequality is replaced. The existing all-field assembly calls
this step with zero readout errors.
-/

namespace FieldTarget.OrbitCap

open PrimePairs
open Filter Topology NumberField MinimalCompositum PrimeHorn
open ArtinPrimitiveRootsConjecture SuperZeta.Moments
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
open CylinderBand CylinderBand.Twelve TurnReading RelativeSelector

theorem estimate : ∃ q : ℕ, q.Prime ∧ CylinderERH.Bound q := by
  obtain ⟨q,hq,h⟩ := cap lowerInclusion
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨N,hv⟩ := (SpireReader.uniform SpireReader.neutral_exists hw
    (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨q, hq, CylinderERH.of_observed hv P ((SpireReader.cap_exact hv P q).mpr h)⟩

end FieldTarget.OrbitCap

#print axioms FieldTarget.OrbitCap.estimate
