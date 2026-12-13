import CylinderShiftedMass
import DirectDottieBridge

namespace PrimeHorn.PrimePair
open FieldTarget FieldTarget.CylinderWindows OrderedMass Finset
noncomputable section

theorem signed_mass_of_marks (P : PlaceChoices) (i : Fin 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 23) :
    (∑ p ∈ S, positiveWeight p) - (∑ p ∈ S, negativeWeight p) =
      3 * (∑ p ∈ S, if normalPreserved (sexticQuaternionWord P p) ∧
        cornerMark (orderedPose (sexticStep P) (p+1) i) ≠
          cornerMark (orderedPose (sexticStep P) p i) then Real.log p else 0) -
      2 * (∑ p ∈ S, if normalPreserved (sexticQuaternionWord P p) then Real.log p else 0) := by
  calc
    _ = ∑ p ∈ S, discriminant23PrimeLogWeight p := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      unfold positiveWeight negativeWeight
      rcases le_total 0 (discriminant23PrimeLogWeight p) with hp|hp
      · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
        ring
      · rw [max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)]
        ring
    _ = _ := shell_from_normal_and_corner P i S hs

/-- The original two-slot paint stores the four cumulative interval endpoints. -/
def massPaint (a b c d : ℝ) : Quaternion ℝ :=
  packPaint ⟨a,b⟩ ⟨c,d⟩

def readMassOverlap (q : Quaternion ℝ) : ℝ :=
  let r := readPaint q
  mass r.1.re r.1.im r.2.re r.2.im

theorem read_mass_overlap (a b c d : ℝ) :
    readMassOverlap (massPaint a b c d) = mass a b c d := by
  simp [readMassOverlap, massPaint, readPaint_pack]

theorem painted_endpoint_residual {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (b-a)+(d-c)-2*readMassOverlap (massPaint a b c d) =
      |a-c|+|b-d|-2*gap a b c d := by
  rw [read_mass_overlap]
  exact endpoint_identity hab hcd

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.signed_mass_of_marks
#print axioms PrimeHorn.PrimePair.read_mass_overlap
#print axioms PrimeHorn.PrimePair.painted_endpoint_residual
