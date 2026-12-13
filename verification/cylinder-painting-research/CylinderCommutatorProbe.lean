import CylinderCubeProbe
import CylinderSquareProbe
import Mathlib.Tactic

/-! Left/right ordered differences are evaluated on the same quaternion.
Neither operation is assumed to recover information lost by projection. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion
noncomputable section

theorem cube_commutator (w x y z : ℝ) :
    CubicProbe.root * ⟨w,x,y,z⟩ -
      (⟨w,x,y,z⟩ : ℍ[ℝ]) * CubicProbe.root =
        ⟨0,0,z,-y⟩ := by
  rw [CubicProbe.ordered_left,CubicProbe.ordered_right]
  apply Quaternion.ext <;> simp <;> ring

theorem square_commutator (w x y z : ℝ) :
    SquareProbe.root * ⟨w,x,y,z⟩ -
      (⟨w,x,y,z⟩ : ℍ[ℝ]) * SquareProbe.root =
        ⟨0,0,Real.sqrt 2*z,-(Real.sqrt 2*y)⟩ := by
  rw [SquareProbe.ordered_left,SquareProbe.ordered_right]
  apply Quaternion.ext <;> simp <;> ring

/-- Two applications of the ordered cubic probe reverse its complementary
plane. The first two coordinates remain absent. -/
theorem cube_commutator_twice (w x y z : ℝ) :
    let q : ℍ[ℝ] := ⟨w,x,y,z⟩
    let d := CubicProbe.root*q-q*CubicProbe.root
    CubicProbe.root*d-d*CubicProbe.root = ⟨0,0,-y,-z⟩ := by
  dsimp only
  rw [cube_commutator,cube_commutator]

theorem cube_commutator_zero_iff (w x y z : ℝ) :
    CubicProbe.root * ⟨w,x,y,z⟩ -
      (⟨w,x,y,z⟩ : ℍ[ℝ]) * CubicProbe.root = 0 ↔ y=0 ∧ z=0 := by
  rw [cube_commutator]
  constructor
  · intro h
    have hz := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    have hy := congrArg (fun q : ℍ[ℝ] => q.imK) h
    exact ⟨by simpa using hy,by simpa using hz⟩
  · rintro ⟨rfl,rfl⟩
    apply Quaternion.ext <;> simp

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.cube_commutator
#print axioms PrimeHorn.InnerPaint.square_commutator
#print axioms PrimeHorn.InnerPaint.cube_commutator_twice
#print axioms PrimeHorn.InnerPaint.cube_commutator_zero_iff
