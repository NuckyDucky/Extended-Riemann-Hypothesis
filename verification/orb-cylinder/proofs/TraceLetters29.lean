import CylinderTwelve
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/- The input here is an individual letter of the twelve-class alphabet. -/
namespace CylinderBand.TraceLetters29
open Twelve
noncomputable section

def frame (r : Fin 4) : Quaternion ℝ :=
  ⟨Q r 0 / 2, Q r 1 / 2, Q r 2 / 2, Q r 3 / 2⟩

def turn : Quaternion ℝ := ⟨1/2,1/2,1/2,1/2⟩

def code (x : Idx) : Quaternion ℝ := frame x.1 * turn ^ x.2.val

theorem unit (x : Idx) : Quaternion.normSq (code x) = 1 := by
  have ht : Quaternion.normSq turn = 1 := by
    norm_num [Quaternion.normSq_def',turn]
  have hq (r) : Quaternion.normSq (frame r) = 1 := by
    fin_cases r <;> norm_num [Quaternion.normSq_def',frame,Q]
  rw [code,map_mul,map_pow,ht,hq,one_pow,one_mul]

def quartuple (x : Idx) : Quaternion ℤ :=
  let q : Fin 4 → Quaternion ℤ :=
    ![⟨1,1,1,-1⟩,⟨1,-1,1,1⟩,⟨1,1,-1,1⟩,⟨1,-1,-1,-1⟩]
  let t : Fin 3 → Quaternion ℤ :=
    ![⟨2,0,0,0⟩,⟨1,1,1,1⟩,⟨-1,1,1,1⟩]
  q x.1 * t x.2

def scaled (q : Quaternion ℤ) : Quaternion ℝ :=
  ⟨q.re / (4:ℝ),q.imI / (4:ℝ),q.imJ / (4:ℝ),q.imK / (4:ℝ)⟩

set_option maxHeartbeats 1200000 in
theorem code_eq (x : Idx) : code x = scaled (quartuple x) := by
  obtain ⟨r,h⟩ := x
  fin_cases r <;> fin_cases h <;> ext <;>
    norm_num [code,frame,Q,turn,scaled,quartuple,pow_two,Quaternion.re_mul,
      Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]

def polynomial (q : Quaternion ℝ) : ℝ := q.re^2 * (1 - 4 * q.imI^2)
def integerTest (q : Quaternion ℤ) : ℤ := q.re^2 * (256 - 4 * q.imI^2)

theorem compatible (p q : Quaternion ℤ) :
    polynomial (star (scaled p) * scaled q) =
    (integerTest (star p * q) : ℝ) / 65536 := by
  simp [scaled,polynomial,integerTest,Quaternion.re_mul,Quaternion.imI_mul]
  ring

set_option maxHeartbeats 2400000 in
theorem finite : ∀ r s : Fin 4, ∀ h b : Fin 3,
    integerTest (star (quartuple (s,b)) * quartuple (r,h)) =
      if (r,h) = (s,b) then 65536 else 0 := by decide +kernel

theorem letter (x y : Idx) :
    polynomial (star (code y) * code x) = if x = y then 1 else 0 := by
  obtain ⟨r,h⟩ := x
  obtain ⟨s,b⟩ := y
  rw [code_eq,code_eq,compatible,finite]
  split <;> norm_num

theorem word {ι : Type*} [Fintype ι] (x y : ι → Idx) [Decidable (x = y)] :
    ∏ i, polynomial (star (code (y i)) * code (x i)) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h,letter]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [letter,if_neg hi])

#print axioms unit
#print axioms finite
#print axioms letter
#print axioms word
end
end CylinderBand.TraceLetters29
