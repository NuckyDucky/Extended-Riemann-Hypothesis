import CylinderEventPartition
import CylinderTranslationOptimal

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset
open scoped Classical
noncomputable section

def cellCandidates (N : ℕ) : Finset ℝ :=
  shiftCandidates (range N) (fun k => (cellInterval k).1) (fun k => (cellInterval k).2)

/-- The best fixed shift is a genuine allocation with the same original
capacities. This does not assert optimality among arbitrary allocations. -/
theorem optimal_shift_residual (P : PlaceChoices) {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    ∃ z ∈ cellCandidates N, ∀ s : ℝ,
      min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N z) a b ≤
      min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N s) a b := by
  obtain ⟨z,hz,hmin⟩ := finite_translation_optimum (range N)
    (cellWeight a b) cellCapacity (fun k => (cellInterval k).1)
    (fun k => (cellInterval k).2)
    (fun k _ => cell_weight_nonneg a b k)
    (fun k _ => cell_capacity_nonneg k)
    (fun k _ => cell_interval_order k)
  refine ⟨z,hz,fun s => ?_⟩
  rw [residual_eq_finite_cell_loss P z ha hab hN,
    residual_eq_finite_cell_loss P s ha hab hN]
  have h := hmin s
  change (∑ k ∈ range N, cellWeight a b k * cellPenalty z k) ≤
    ∑ k ∈ range N, cellWeight a b k * cellPenalty s k at h
  linarith only [h]

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.optimal_shift_residual
