import SexticTraceArea

namespace PrimeHorn.PrefixEnvelope

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Finset NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open scoped Classical

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

def Eligible (p : ℕ) : Prop :=
  relativeGoodPrime F23 L23 p ∧ rationalPrimeSplitsCompletely F23 p

def Green (p : ℕ) : Prop := rationalPrimeSplitsCompletely L23 p

#print axioms Eligible
#print axioms Green

end
end PrimeHorn.PrefixEnvelope
