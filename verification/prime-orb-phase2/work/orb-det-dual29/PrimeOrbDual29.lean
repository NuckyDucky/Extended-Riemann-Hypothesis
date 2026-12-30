import PrimeOrbTriangleCore29

/-! # One isolating mark per pivot implies independence
Apply the mark at p to an arbitrary rational relation. Each other term
vanishes, leaving the p coefficient times a nonzero integer, cast to ℚ. -/
namespace PrimeOrb.Determinant
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle

variable {w r : ℕ}

theorem independent_of_marks (t : Fin r → Term w)
    (h : ∀ p, ∃ f : Quad w → ℤ,
      (∀ i, i ≠ p → pairing f (read (t i)) = 0) ∧ pairing f (read (t p)) ≠ 0) :
    LinearIndependent ℚ (col t) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c relation p
  obtain ⟨f,off,onPivot⟩ := h p
  have atPoint (x : Quad w) : ∑ i, c i * col t i x = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun relation x
  have tested : ∑ i, c i * (pairing f (read (t i)) : ℚ) = 0 := by
    calc
      _ = ∑ x, (f x : ℚ) * (∑ i, c i * col t i x) := by
        simp only [pairing, col, Int.cast_sum, Int.cast_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
        exact mul_left_comm _ _ _
      _ = 0 := by simp only [atPoint, mul_zero, sum_const_zero]
  rw [sum_eq_single_of_mem p (mem_univ _)] at tested
  · exact (mul_eq_zero.mp tested).resolve_right (Int.cast_ne_zero.mpr onPivot)
  · intro i _ hi
    rw [off i hi, Int.cast_zero, mul_zero]

end PrimeOrb.Determinant

#print axioms PrimeOrb.Determinant.independent_of_marks

