import CylinderDworkWeights
import CylinderTwelve

/-! Use the existing, unchanged twelve-class matrix, not a duplicate.
Inputs are already-classified labels. The arithmetic place-to-class
identification is supplied elsewhere by FrobeniusTurns/PaintedMatrixTurn. -/

namespace FieldTarget.DworkCylinder
open CylinderBand.Twelve
noncomputable section

def rowMass (j i : Idx) : ℝ :=
  (∑ k, M j k * M i k)/24

def rowMark (i : Idx) : ℝ :=
  if i.1 = 0 then 8 * A i.2 2 else 0

/-- The residue-one turn slot has weight 1/2 for a single direction;
the identity slot has weight one. Both are read by the very same matrix. -/
theorem signed_row (i : Idx) :
    rowMark i =
      16 * (rowMass (0,2) i - rowMass (0,0) i) := by
  rcases i with ⟨r,k⟩
  simp only [rowMass, row_dot]
  fin_cases r <;> fin_cases k <;> norm_num [rowMark, CylinderBand.Twelve.multiplicity, A]

theorem signed_weight (i : Idx) (p : ℝ) :
    (rowMark i * Real.log p) * dwork p =
      16 * (rowMass (0,2) i - rowMass (0,0) i) * (dwork p * Real.log p) := by
  rw [signed_row]
  ring

theorem signed_band {ι : Type*} (S : Finset ι) (lab : ι → Idx) (p : ι → ℝ) :
    (∑ i ∈ S, (rowMark (lab i) * Real.log (p i)) * dwork (p i)) =
      16 * ((∑ i ∈ S, rowMass (0,2) (lab i) * (dwork (p i) * Real.log (p i))) -
        (∑ i ∈ S, rowMass (0,0) (lab i) * (dwork (p i) * Real.log (p i)))) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [signed_weight]
  ring

/-- General finite-layer bookkeeping with explicit degree and direction
weights. No equality of direction masses is presumed. -/
theorem layer_weighted {ι G : Type*} (S : Finset ι) (H : Finset G)
    (μ : G → ι → ℝ) (e : G) (p : ι → ℝ) (dB dL : ℝ) :
    (∑ i ∈ S, (dB*(∑ g ∈ H, μ g i)-dL*μ e i)*Real.log (p i)*dwork (p i)) =
      dB*(∑ g ∈ H, ∑ i ∈ S, μ g i*(dwork (p i)*Real.log (p i))) -
      dL*(∑ i ∈ S, μ e i*(dwork (p i)*Real.log (p i))) := by
  classical
  have he : (∑ i ∈ S, (dB*(∑ g ∈ H, μ g i)-dL*μ e i)*Real.log (p i)*dwork (p i)) =
      (∑ i ∈ S, dB*(∑ g ∈ H, μ g i*(dwork (p i)*Real.log (p i)))) -
      (∑ i ∈ S, dL*(μ e i*(dwork (p i)*Real.log (p i)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring
  rw [he, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

end
end FieldTarget.DworkCylinder

#print axioms FieldTarget.DworkCylinder.signed_row
#print axioms FieldTarget.DworkCylinder.signed_weight
#print axioms FieldTarget.DworkCylinder.signed_band
#print axioms FieldTarget.DworkCylinder.layer_weighted
