import PrimeOrbOrdered29

/-! Exact lower bounds on the cost in Ordered.binary.
These constrain the width-only row count, irrespective of table entries. -/
noncomputable section
namespace PrimeOrb.RowFloor
open FieldTarget FieldTarget.AxisTables PrimeOrb.Ordered
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def fill (w v : ℕ) : Term w :=
  ⟨w-v,min w v,by omega,fun _ _ _ => 1,fun _ _ _ => 1,
    fun _ _ _ => 1,fun _ _ _ => 1,0⟩

theorem legal (w v : ℕ) : Binary (fill w v) := by
  simp [Binary,fill]

def three (j : Fin 5) := fill 3 (![0,1,2,2,3] j)
def four (j : Fin 6) := fill 4 (![0,1,1,3,3,4] j)

theorem floor_three :
    (∀ j, Binary (three j)) ∧
    (∀ m : ℕ, 0 < m → m ≤ 2^3 →
      53*(2^3*m) ≤ 56*(∑ j, rows (three j) m) ∧
      53*(2^3*m) ≤ 56*(∑ j, rows (CylinderShop.flip (three j)) m)) ∧
    (∑ j, rows (CylinderShop.flip (three j)) 7) = 53 := by
  refine ⟨fun j => legal _ _,?_,?_⟩
  · intro m hm hu
    norm_num at hu
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    interval_cases m <;> decide
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide

theorem floor_four :
    (∀ j, Binary (four j)) ∧
    (∀ m : ℕ, 0 < m → m ≤ 2^4 →
      273*(2^4*m) ≤ 256*(∑ j, rows (four j) m) ∧
      273*(2^4*m) ≤ 256*(∑ j, rows (CylinderShop.flip (four j)) m)) ∧
    (∑ j, rows (four j) 16) = 273 := by
  refine ⟨fun j => legal _ _,?_,?_⟩
  · intro m hm hu
    norm_num at hu
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    interval_cases m <;> decide
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide

end PrimeOrb.RowFloor
end
#print axioms PrimeOrb.RowFloor.floor_three
#print axioms PrimeOrb.RowFloor.floor_four
