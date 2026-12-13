import PrimeHorn
import Mathlib.Tactic

/-! The principal cubic root of -i, in the original rail frame.
Ordered multiplication and geometric conjugation are different experiments. -/
namespace PrimeHorn.CubicProbe
open scoped Quaternion
noncomputable section

def root : ℍ[ℝ] := ⟨Real.sqrt 3/2,-(1/2),0,0⟩
def minusI : ℍ[ℝ] := ⟨0,-1,0,0⟩

theorem square_reverse_rotor :
    root^2 = ⟨1/2,-(Real.sqrt 3/2),0,0⟩ := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [pow_two]
  apply Quaternion.ext
  all_goals simp [root]
  all_goals nlinarith only [h]

theorem cube_minusI : root^3 = minusI := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [show (3:ℕ)=2+1 by decide,pow_succ,square_reverse_rotor]
  apply Quaternion.ext
  all_goals simp [root,minusI]
  all_goals nlinarith only [h]

theorem sixth_neg_one : root^6 = (-1:ℍ[ℝ]) := by
  rw [show (6:ℕ)=3*2 by decide,pow_mul,cube_minusI,pow_two]
  apply Quaternion.ext <;> norm_num [minusI]

theorem twelfth_one : root^12 = (1:ℍ[ℝ]) := by
  rw [show (12:ℕ)=6*2 by decide,pow_mul,sixth_neg_one]
  norm_num

theorem unit_norm : Quaternion.normSq root = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp [root,Quaternion.normSq_def']
  nlinarith only [h]

theorem ordered_three (q : ℍ[ℝ]) :
    root^3*q = ⟨q.imI,-q.re,q.imK,-q.imJ⟩ := by
  rw [cube_minusI]
  apply Quaternion.ext <;> simp [minusI]

theorem ordered_six (q : ℍ[ℝ]) : root^6*q = -q := by
  rw [sixth_neg_one,neg_one_mul]

theorem conjugate_coordinates (w x y z : ℝ) :
    paint root ⟨w,x,y,z⟩ =
      ⟨w,x,y/2+Real.sqrt 3*z/2,z/2-Real.sqrt 3*y/2⟩ := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hh (v : ℝ) : (Real.sqrt 3)^2*v = 3*v := by rw [h]
  apply Quaternion.ext
  all_goals simp [paint,root]
  all_goals nlinarith only [hh w,hh x,hh y,hh z]

theorem ordered_left (w x y z : ℝ) :
    root * ⟨w,x,y,z⟩ =
      ⟨Real.sqrt 3*w/2+x/2,Real.sqrt 3*x/2-w/2,
        Real.sqrt 3*y/2+z/2,Real.sqrt 3*z/2-y/2⟩ := by
  apply Quaternion.ext <;> simp [root] <;> ring

theorem ordered_right (w x y z : ℝ) :
    (⟨w,x,y,z⟩:ℍ[ℝ])*root =
      ⟨Real.sqrt 3*w/2+x/2,Real.sqrt 3*x/2-w/2,
        Real.sqrt 3*y/2-z/2,Real.sqrt 3*z/2+y/2⟩ := by
  apply Quaternion.ext <;> simp [root] <;> ring

end
end PrimeHorn.CubicProbe

#print axioms PrimeHorn.CubicProbe.square_reverse_rotor
#print axioms PrimeHorn.CubicProbe.cube_minusI
#print axioms PrimeHorn.CubicProbe.sixth_neg_one
#print axioms PrimeHorn.CubicProbe.twelfth_one
#print axioms PrimeHorn.CubicProbe.unit_norm
#print axioms PrimeHorn.CubicProbe.ordered_three
#print axioms PrimeHorn.CubicProbe.ordered_six
#print axioms PrimeHorn.CubicProbe.conjugate_coordinates
#print axioms PrimeHorn.CubicProbe.ordered_left
#print axioms PrimeHorn.CubicProbe.ordered_right
