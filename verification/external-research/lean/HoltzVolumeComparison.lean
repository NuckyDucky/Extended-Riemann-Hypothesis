import Mathlib

namespace ERH.ExternalResearch.Holtz

/-- Scalar deduction after the same-subspace upper and lower
volume estimates in Proposition 5.1 have been proved. -/
theorem volume_comparison_excess (G H n K h m r EU EL : ℝ)
    (hcomparison : G ≤ H / n + K)
    (hupper : H / n ≤ h - m * r + EU)
    (hlower : h - EL ≤ G) :
    m * r ≤ EU + EL + K := by
  linarith

/-- The exact normalization used to pass from the excess mr
to the weighted centered prime remainder. -/
theorem normalized_excess_le (m a B r E : ℝ)
    (hm : 0 < m) (ha : 0 < a) (hB : 0 < B) (h : m * r ≤ E) :
    r / (a * B) ≤ E / (m * a * B) := by
  apply (le_div_iff₀ (by positivity : 0 < m * a * B)).2
  calc
    r / (a * B) * (m * a * B) = m * r := by
      field_simp [ne_of_gt ha, ne_of_gt hB]
      <;> ring
    _ ≤ E := h

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.volume_comparison_excess
#print axioms ERH.ExternalResearch.Holtz.normalized_excess_le
