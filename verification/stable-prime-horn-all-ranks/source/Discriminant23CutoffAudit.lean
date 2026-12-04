import Discriminant23CubicRootTrace

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset NumberField Polynomial
open private cubic cubic_monic from Discriminant23FactorialSplitMask

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem cubicRootCount_eq_filter {p : ℕ} [NeZero p] (hp : p.Prime) :
    discriminant23CubicRootCount p = ((univ : Finset (ZMod p)).filter
      (fun a ↦ a^3 - a - 1 = 0)).card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [discriminant23CubicRootCount, dite_eq_left hp]
  congr 1
  ext a
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots (cubic_monic (ZMod p)).ne_zero]
  simp [IsRoot.def, cubic]

#print axioms cubicRootCount_eq_filter

end
end SuperZetaResearch.Discriminant23SplitMass
