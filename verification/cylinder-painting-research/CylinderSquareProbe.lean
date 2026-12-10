import PrimeHorn
import Mathlib.Tactic

namespace PrimeHorn.SquareProbe
open scoped Quaternion
noncomputable section

def root : ℍ[ℝ] := ⟨Real.sqrt 2/2,-(Real.sqrt 2/2),0,0⟩
def minusI : ℍ[ℝ] := ⟨0,-1,0,0⟩

theorem square_minusI : root^2 = minusI := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [pow_two]
  apply Quaternion.ext
  all_goals simp [root,minusI]
  all_goals nlinarith only [h]

theorem fourth_neg_one : root^4 = (-1:ℍ[ℝ]) := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,square_minusI,pow_two]
  apply Quaternion.ext <;> norm_num [minusI]

theorem eighth_one : root^8 = (1:ℍ[ℝ]) := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,fourth_neg_one]
  norm_num

theorem unit_norm : Quaternion.normSq root = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp [root,Quaternion.normSq_def']
  nlinarith only [h]

theorem ordered_two (q : ℍ[ℝ]) :
    root^2*q = ⟨q.imI,-q.re,q.imK,-q.imJ⟩ := by
  rw [square_minusI]
  apply Quaternion.ext <;> simp [minusI]

theorem ordered_four (q : ℍ[ℝ]) : root^4*q = -q := by
  rw [fourth_neg_one,neg_one_mul]

theorem conjugate_coordinates (w x y z : ℝ) :
    paint root ⟨w,x,y,z⟩ = ⟨w,x,z,-y⟩ := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hh (v : ℝ) : (Real.sqrt 2)^2*v = 2*v := by rw [h]
  apply Quaternion.ext
  all_goals simp [paint,root]
  all_goals nlinarith only [hh w,hh x,hh y,hh z]

theorem ordered_left (w x y z : ℝ) :
    root*⟨w,x,y,z⟩ =
      ⟨Real.sqrt 2*(w+x)/2,Real.sqrt 2*(x-w)/2,
       Real.sqrt 2*(y+z)/2,Real.sqrt 2*(z-y)/2⟩ := by
  apply Quaternion.ext <;> simp [root] <;> ring

theorem ordered_right (w x y z : ℝ) :
    (⟨w,x,y,z⟩:ℍ[ℝ])*root =
      ⟨Real.sqrt 2*(w+x)/2,Real.sqrt 2*(x-w)/2,
       Real.sqrt 2*(y-z)/2,Real.sqrt 2*(z+y)/2⟩ := by
  apply Quaternion.ext <;> simp [root] <;> ring

end
end PrimeHorn.SquareProbe

#print axioms PrimeHorn.SquareProbe.square_minusI
#print axioms PrimeHorn.SquareProbe.fourth_neg_one
#print axioms PrimeHorn.SquareProbe.eighth_one
#print axioms PrimeHorn.SquareProbe.unit_norm
#print axioms PrimeHorn.SquareProbe.ordered_two
#print axioms PrimeHorn.SquareProbe.ordered_four
#print axioms PrimeHorn.SquareProbe.conjugate_coordinates
#print axioms PrimeHorn.SquareProbe.ordered_left
#print axioms PrimeHorn.SquareProbe.ordered_right
