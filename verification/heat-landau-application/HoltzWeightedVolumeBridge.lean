import HoltzVolumeComparison

namespace ERH.ExternalResearch.Holtz

open scoped BigOperators

/-- Signed, weighted, finite accumulation of the same-subspace inequalities.
The upper and lower volume estimates are inputs at every chosen scale. -/
theorem weighted_volume_excess_le {ι : Type*} (S : Finset ι)
    (W G H n K h m r EU EL a B : ι → ℝ)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (hm : ∀ i ∈ S, 0 < m i)
    (ha : ∀ i ∈ S, 0 < a i)
    (hB : ∀ i ∈ S, 0 < B i)
    (hc : ∀ i ∈ S, G i ≤ H i / n i + K i)
    (hu : ∀ i ∈ S, H i / n i ≤ h i - m i * r i + EU i)
    (hl : ∀ i ∈ S, h i - EL i ≤ G i) :
    (∑ i ∈ S, W i * (r i / (a i * B i))) ≤
      ∑ i ∈ S, W i * ((EU i + EL i + K i) / (m i * a i * B i)) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (normalized_excess_le (m i) (a i) (B i) (r i) (EU i + EL i + K i)
      (hm i hi) (ha i hi) (hB i hi)
      (volume_comparison_excess (G i) (H i) (n i) (K i) (h i)
        (m i) (r i) (EU i) (EL i) (hc i hi) (hu i hi) (hl i hi)))
    (hW i hi)

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.weighted_volume_excess_le
