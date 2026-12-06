import PrimeHornRankArrivals
import CylinderTraceConjugate
import CylinderPrimePairArithmetic

namespace FieldTarget.CylinderWindows

open PrimeHorn SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

noncomputable section

/-- The quadratic baseline minus the Rankin--Selberg coefficient recovers the
original signed trace at each power of an unramified Frobenius. -/
theorem baseline_sub_tensor (g : Equiv.Perm (Fin 3)) (k : ℕ) :
    (1 + ((Equiv.Perm.sign (g^k) : ℤˣ) : ℤ)) -
      s3StandardTrace (g^k) * s3StandardTrace ((g^k)⁻¹) = -s3StandardTrace (g^k) := by
  rw [trace_conjugate_square]
  ring

theorem painted_baseline_sub_tensor (P : PlaceChoices) (p : ℕ) :
    (if p.Prime ∧ p ≠ 23 then
      let g := readStep (paintedPath (sexticStep P) p) (paintedPath (sexticStep P) (p+1))
      (((1 + ((Equiv.Perm.sign g : ℤˣ) : ℤ)) -
        s3StandardTrace g * s3StandardTrace g⁻¹ : ℤ) : ℝ)
    else 0) * Real.log p = discriminant23PrimeLogWeight p := by
  rw [← signedPrimeCoefficient_mul_log P]
  congr 1
  unfold signedPrimeCoefficient decodedPrimeTrace
  split_ifs
  · let g := readStep (paintedPath (sexticStep P) p) (paintedPath (sexticStep P) (p+1))
    change ((1 + ((Equiv.Perm.sign g : ℤˣ) : ℤ) -
      s3StandardTrace g * s3StandardTrace g⁻¹ : ℤ) : ℝ) = -(s3StandardTrace g : ℝ)
    have he := baseline_sub_tensor g 1
    simp only [pow_one] at he
    rw [he, Int.cast_neg]
  · rfl

#print axioms baseline_sub_tensor
#print axioms painted_baseline_sub_tensor

end
end FieldTarget.CylinderWindows
