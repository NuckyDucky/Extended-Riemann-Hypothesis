import PrimeHornOrderedPathArithmetic
import PrimeHornSexticWindow

namespace PrimeHorn

open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open scoped NumberField

noncomputable section

theorem paintedBlockNet_eq_volumes (places : PlaceChoices) {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    paintedBlockNet (paintedPath (sexticStep places)) N a b =
      signedDiskVolume 1 exactTraceReading a b -
        signedDiskVolume (-1) (fun u => -exactTraceReading u) a b := by
  simp only [paintedBlockNet, sextic_path_weight]
  exact (sextic_window_volume_difference hN).symm


end
end PrimeHorn

#print axioms PrimeHorn.paintedBlockNet_eq_volumes
