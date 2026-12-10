import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

namespace CylinderUnitCornerPaint
open scoped Quaternion
noncomputable section

def I : ℍ[ℝ] := ⟨0,1,0,0⟩
def J : ℍ[ℝ] := ⟨0,0,1,0⟩

theorem two_orders (w x y z : ℝ) :
    let Q : ℍ[ℝ] := ⟨w,x,y,z⟩
    I*Q*J = ⟨z,-y,-x,w⟩ ∧ J*Q*I = ⟨-z,-y,-x,-w⟩ := by
  dsimp only
  constructor <;> apply Quaternion.ext <;> simp [I,J]

/-- On a painted arithmetic window this component reads back its signed scalar. -/
theorem read_scalar (Q : ℍ[ℝ]) :
    ((I*Q*J).imK - (J*Q*I).imK)/2 = Q.re := by
  rcases Q with ⟨w,x,y,z⟩
  obtain ⟨hl,hr⟩ := two_orders w x y z
  rw [hl,hr]
  change (w - -w)/2 = w
  ring

def weighted (a b c : ℝ) : ℍ[ℝ] :=
  ⟨0,(a-c)/Real.sqrt 2,(b-a)/Real.sqrt 2,(b-c)/Real.sqrt 2⟩

theorem weighted_norm (a b c : ℝ) :
    Quaternion.normSq (weighted a b c) =
      ((a-b)^2 + (b-c)^2 + (c-a)^2)/2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
  simp [weighted, Quaternion.normSq_def']
  field_simp
  ring_nf at h ⊢
  simp_all
  ring

/-- Applies to unit quaternions, and more generally to any group. -/
theorem seventh_cycle {G : Type*} [Group G] (u v : G)
    (hs : u^3 = u*v⁻¹) (hp : u^3 = v^2) :
    v = (u^2)⁻¹ ∧ u^7 = 1 := by
  have hi : u^2 = v⁻¹ := mul_left_cancel (a := u) (by
    calc u*u^2 = u^3 := by group
         _ = u*v⁻¹ := hs)
  have hv : v = (u^2)⁻¹ := by rw [hi, inv_inv]
  refine ⟨hv, ?_⟩
  calc u^7 = u^3 * (u^2)^2 := by group
       _ = ((u^2)⁻¹)^2 * (u^2)^2 := by rw [hp,hv]
       _ = 1 := by group

end
end CylinderUnitCornerPaint

#print axioms CylinderUnitCornerPaint.two_orders
#print axioms CylinderUnitCornerPaint.read_scalar
#print axioms CylinderUnitCornerPaint.weighted_norm
#print axioms CylinderUnitCornerPaint.seventh_cycle
