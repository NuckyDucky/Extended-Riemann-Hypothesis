import PrimeHornFrobeniusCountBound

namespace PrimeHorn

open Finset FieldTarget

noncomputable section

def FirstRank (f : ℕ → ℕ) (r m : ℕ) : Prop := r ≤ f m ∧ ∀ u < m, f u < r


end
end PrimeHorn

#print axioms PrimeHorn.FirstRank
