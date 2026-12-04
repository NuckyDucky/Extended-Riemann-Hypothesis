import PrimeHornPrefixEnvelope
import CylinderPrimePairArithmetic

namespace PrimeHorn.CylinderAudit

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open PrefixEnvelope
open private splitCodes splitCodes_eq from SexticTraceArea
open scoped Classical ComplexConjugate

/-- Three roots in the displayed loop are precisely the eligible green primes.
This also covers the ramified input in the executable classification. -/
theorem displayed_three_iff_eligible_green {p : ℕ} (hp : p.Prime) :
    cubicRootCount p = 3 ↔ Eligible p ∧ Green p := by
  rw [displayed_roots_eq_field_roots hp, ← sexticPrimeCodeCount_eq_rootCount hp]
  have h := Finset.ext_iff.mp (splitCodes_eq p) p
  simpa [splitCodes, relativeGoodSplitPrimes, Nat.mem_primesLE, hp, Eligible, Green] using h

#print axioms displayed_three_iff_eligible_green

end PrimeHorn.CylinderAudit
