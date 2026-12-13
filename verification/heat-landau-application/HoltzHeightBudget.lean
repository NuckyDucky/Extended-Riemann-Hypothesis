import New.Heights.Heights

namespace ERH.ExternalResearch.Holtz

open scoped BigOperators

/-- Multiplicative cancellation converts the compact adelic height
upper bounds into a signed lower bound on the total budget. -/
theorem reciprocal_height_budget {a b : ℝ} {y z : PrimePadicIso → ℂ}
    (hy : HeightLe a y) (hz : HeightLe b z) (hc : y * z = 1) :
    0 ≤ a + b := by
  have h := hy.mul hz
  rw [hc] at h
  exact h.nonneg

theorem finite_unit_product_height_budget {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (y : ι → PrimePadicIso → ℂ)
    (hy : ∀ i ∈ S, HeightLe (c i) (y i))
    (hc : (∏ i ∈ S, y i) = 1) :
    0 ≤ ∑ i ∈ S, c i := by
  have h := HeightLe.prod (s := S) hy
  rw [hc] at h
  exact h.nonneg

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.reciprocal_height_budget
#print axioms ERH.ExternalResearch.Holtz.finite_unit_product_height_budget
