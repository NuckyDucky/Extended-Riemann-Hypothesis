import CylinderMatchingLoss

namespace PrimeHorn.PrimePair
open Finset
noncomputable section

def pairValue (a b : ℝ) (p q : ℕ) : ℝ :=
  pulseVolume a b (max (Real.log p) (Real.log q))
    (min (Real.log (2*(p:ℝ))) (Real.log (2*(q:ℝ))))

/-- Nonnegative row and column potentials dominate every possible edge. -/
def DualFeasible (N : ℕ) (a b : ℝ) (f g : ℕ → ℝ) : Prop :=
  (∀ p ∈ range N, 0 ≤ f p) ∧ (∀ q ∈ range N, 0 ≤ g q) ∧
    (∀ p ∈ range N, ∀ q ∈ range N, pairValue a b p q ≤ f p + g q)

def dualValue (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  (∑ p ∈ range N, positiveWeight p * f p) +
    ∑ q ∈ range N, negativeWeight q * g q

/-- Weak duality gives a checkable upper certificate on ANY allocation's
overlap. It is not necessary to assume a particular transport algorithm. -/
theorem overlap_le_dual {N : ℕ} (A : Allocation N) (a b : ℝ) (f g : ℕ → ℝ)
    (h : DualFeasible N a b f g) : overlap A a b ≤ dualValue N f g := by
  obtain ⟨hf,hg,hedge⟩ := h
  have hcol : (∑ p ∈ range N, ∑ q ∈ range N, A.amount p q * g q) =
      ∑ q ∈ range N, (∑ p ∈ range N, A.amount p q) * g q := by
    calc
      _ = ∑ q ∈ range N, ∑ p ∈ range N, A.amount p q * g q := Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_mul]
  calc
    overlap A a b ≤ ∑ p ∈ range N, ∑ q ∈ range N, A.amount p q*(f p+g q) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (hedge p hp q hq) (A.nonneg p hp q hq)
    _ = (∑ p ∈ range N, (∑ q ∈ range N, A.amount p q)*f p) +
        ∑ q ∈ range N, (∑ p ∈ range N, A.amount p q)*g q := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hcol]
      simp_rw [Finset.sum_mul]
    _ ≤ dualValue N f g := by
      unfold dualValue
      apply add_le_add
      · exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (A.rows p hp) (hf p hp))
      · exact sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (A.cols q hq) (hg q hq))

theorem residual_ge_dual {N : ℕ} (A : Allocation N) (a b : ℝ) (f g : ℕ → ℝ)
    (h : DualFeasible N a b f g) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) - dualValue N f g ≤
      min (gross N positiveWeight a b) (gross N negativeWeight a b) - overlap A a b := by
  linarith only [overlap_le_dual A a b f g h]

theorem primal_dual_optimal {N : ℕ} (A : Allocation N) (a b : ℝ) (f g : ℕ → ℝ)
    (h : DualFeasible N a b f g) (he : overlap A a b = dualValue N f g) :
    ∀ B : Allocation N, overlap B a b ≤ overlap A a b := by
  intro B
  rw [he]
  exact overlap_le_dual B a b f g h

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.overlap_le_dual
#print axioms PrimeHorn.PrimePair.residual_ge_dual
#print axioms PrimeHorn.PrimePair.primal_dual_optimal
