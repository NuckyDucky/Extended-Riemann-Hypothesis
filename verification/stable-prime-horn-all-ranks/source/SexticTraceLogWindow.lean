import SexticTracePrime

namespace SuperZetaResearch.LiuComparison

open Nat Finset
open SuperZetaResearch.Discriminant23SplitMass

open scoped Classical in
noncomputable def threeCycleBand (M : ℕ) : Finset ℕ :=
  (primesLE M).filter (fun p => M<2*p ∧ sexticPrimeCodeCount p=0)

#print axioms threeCycleBand

end SuperZetaResearch.LiuComparison
