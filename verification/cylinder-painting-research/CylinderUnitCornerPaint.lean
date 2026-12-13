import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Exp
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

namespace CylinderUnitCornerPaint
open scoped Quaternion
noncomputable section

/-- The signed score in cutoff units equals the existing log-coordinate height. -/
theorem cutoff_normalization (S u : ℝ) :
    S / Real.sqrt (Real.exp u) = S * Real.exp (-(u/2)) := by
  rw [← Real.exp_half, Real.exp_neg, div_eq_mul_inv]

/-- Scaling a full painted window by sqrt(x) scales its squared energy by x. -/
theorem normalized_energy (S D x : ℝ) (hx : 0 < x) :
    (S/Real.sqrt x)^2 + 3*(D/Real.sqrt x)^2 = (S^2+3*D^2)/x ∧
    (S/Real.sqrt x)*Real.sqrt x = S := by
  constructor
  · rw [div_pow, div_pow, Real.sq_sqrt hx.le]
    ring
  · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hx).ne'

/-- Unit-paint normalization: a direction of zero is recorded as zero.
The saved magnitude and the signed unit component recover the original score. -/
theorem magnitude_normalization (S D : ℝ) :
    let M := Real.sqrt (S^2+3*D^2)
    |S/M| ≤ 1 ∧ (S/M)*M = S := by
  dsimp only
  have hn : 0 ≤ S^2+3*D^2 := by positivity
  have he := Real.sq_sqrt hn
  by_cases hz : Real.sqrt (S^2+3*D^2) = 0
  · rw [hz] at he ⊢
    have hs : S=0 := by nlinarith [sq_nonneg S,sq_nonneg D]
    simp [hs]
  · have hp := lt_of_le_of_ne (Real.sqrt_nonneg (S^2+3*D^2)) (Ne.symm hz)
    refine ⟨?_, div_mul_cancel₀ _ hz⟩
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    nlinarith [sq_abs S, abs_nonneg S, sq_nonneg D]

/-- Twice the order-odd channel for any two probes on the real-i plane. -/
theorem axial_order_difference (a b c d w x y z : ℝ) :
    let u : ℍ[ℝ] := ⟨a,b,0,0⟩
    let v : ℍ[ℝ] := ⟨c,d,0,0⟩
    let Q : ℍ[ℝ] := ⟨w,x,y,z⟩
    u*Q*v-v*Q*u = ⟨0,0,-2*(b*c-a*d)*z,2*(b*c-a*d)*y⟩ := by
  dsimp only
  apply Quaternion.ext <;> simp <;> ring

/-- Retaining the magnitude gives an exact squared endpoint score on the
original fixed-normal arithmetic window; `h` can be either probe's gain. -/
theorem fixed_normal_energy (w t h : ℝ) :
    let Q : ℍ[ℝ] := ⟨w,t,t,-t⟩
    let odd : ℍ[ℝ] := ⟨0,0,h*t,h*t⟩
    2*h^2*Quaternion.normSq Q - 3*Quaternion.normSq odd = 2*h^2*w^2 := by
  simp [Quaternion.normSq_def']
  ring

end
end CylinderUnitCornerPaint

#print axioms CylinderUnitCornerPaint.two_orders
#print axioms CylinderUnitCornerPaint.read_scalar
#print axioms CylinderUnitCornerPaint.weighted_norm
#print axioms CylinderUnitCornerPaint.seventh_cycle
#print axioms CylinderUnitCornerPaint.axial_order_difference
#print axioms CylinderUnitCornerPaint.fixed_normal_energy
#print axioms CylinderUnitCornerPaint.cutoff_normalization
#print axioms CylinderUnitCornerPaint.normalized_energy
#print axioms CylinderUnitCornerPaint.magnitude_normalization
