import OrderedMassCapacity
import CylinderPrimePairOverlap
import FieldResults

namespace PrimeHorn.PrimePair
open OrderedMass Finset
noncomputable section
def orderedAllocation (N : ℕ) : Allocation N where
  amount p q := mass (massPrefix positiveWeight p) (massPrefix positiveWeight (p+1))
    (massPrefix negativeWeight q) (massPrefix negativeWeight (q+1))
  nonneg _p _ _q _ := mass_nonneg _ _ _ _
  rows p _ := row_capacity positiveWeight negativeWeight
    (fun _p => le_max_right _ _) (fun _p => le_max_right _ _) p N
  cols q _ := col_capacity positiveWeight negativeWeight
    (fun _p => le_max_right _ _) (fun _p => le_max_right _ _) q N
theorem ordered_all_rank_bound (P : PlaceChoices) {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    AllRanks.area P a b ≤ min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (orderedAllocation N) a b := by
  linarith [area_add_overlap_le (orderedAllocation N) P ha hab hN]
end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.orderedAllocation
#print axioms PrimeHorn.PrimePair.ordered_all_rank_bound
#check @FieldTarget.Results.sexticRH_of_pair_budget
