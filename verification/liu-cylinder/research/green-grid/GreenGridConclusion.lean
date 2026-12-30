import GreenGridAllPowers

/-! Apply the earlier Plan A implication only after proving the tail
estimate. This is a route with the historical tensor input. -/
namespace GreenGrid.Historical
open FieldTarget ArtinPrimitiveRootsConjecture

theorem via_progression (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  tail_erh (fun F _ _ _ _ _ => all_powers F) M

#print axioms via_progression
end GreenGrid.Historical
