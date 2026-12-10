import CylinderCubeProbe
import CylinderSquareProbe
import PrimeHornCoordinates
import Mathlib.Tactic

/-! Match both roots to the actual unit triangle, without changing the
original corner convention. These are finite continuous rotation tests. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion
noncomputable section

theorem cube_reverse_turn :
    paint (CubicProbe.root^2) cornerA = cornerC ∧
    paint (CubicProbe.root^2) cornerB = cornerA ∧
    paint (CubicProbe.root^2) cornerC = cornerB := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [CubicProbe.square_reverse_rotor]
  refine ⟨?_,?_,?_⟩
  all_goals apply Quaternion.ext
  all_goals simp [paint,cornerA,cornerB,cornerC]
  all_goals nlinarith [hs,congrArg (fun t : ℝ => t*Real.sqrt 3) hs]

theorem square_quarter_turn :
    paint SquareProbe.root cornerA = ⟨0,0,0,-1⟩ := by
  rw [cornerA,SquareProbe.conjugate_coordinates]
  apply Quaternion.ext <;> norm_num

theorem same_axial_projection_test {a b : ℂ} (h : a=b) (f : ℂ → ℝ) :
    f a = f b := congrArg f h

/-- The primitive twelfth-root candidate in the complex rail subalgebra,
with the same sign convention as the geometric cube-root rotor. -/
def complexRoot : ℂ := ⟨Real.sqrt 3/2,-(1/2)⟩

theorem complexRoot_cube : complexRoot^3 = -Complex.I := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  all_goals simp [complexRoot,pow_succ,Complex.mul_re,Complex.mul_im]
  all_goals nlinarith [h,congrArg (fun t : ℝ => t*Real.sqrt 3) h]

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.cube_reverse_turn
#print axioms PrimeHorn.InnerPaint.square_quarter_turn
#print axioms PrimeHorn.InnerPaint.same_axial_projection_test
#print axioms PrimeHorn.InnerPaint.complexRoot_cube
