import PrimeHornAllRanks
import PrimeHornMarkerQuadrature

namespace PrimeHorn.TrajectoryCompatibility

open AllRanks Finset

noncomputable section

/-- The existing unconditional marker estimate, with all actual green ranks
and the two partial end blocks built into the partition. -/
theorem area_le_marker_join_and_drift (P : PlaceChoices) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    let N := ⌊Real.exp b⌋₊ + 1
    let t := cut P a b N
    area P a b ≤ joinCost (range (N+1)) (fun i => leftScoreNet P N (t i) (t (i+1))) +
      2 * ∑ i ∈ range (N+1), blockDriftBound (t i) (t (i+1)) := by
  let N := ⌊Real.exp b⌋₊ + 1
  let t := cut P a b N
  have hs : t 0 = a := rfl
  have he : t (N+1) = b := by simp [t,cut]
  have hN : Real.exp b < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (Real.exp b)
  have bound := smaller_volume_le_marker_join_add_drift P t (cut_mono P hab N)
    (hs ▸ ha) (N+1) N (he.symm ▸ hN)
  rw [hs,he] at bound
  exact (area_eq_full_window P ha hab).le.trans bound

#print axioms PrimeHorn.TrajectoryCompatibility.area_le_marker_join_and_drift

end
end PrimeHorn.TrajectoryCompatibility
