import PrimeOrbQuaternionTest29
import PrimeOrbUnit29

/-!
# Independent markings can give false positives at an allowed width

Use the existing two binary columns from Triangle.Unit. Two singleton
marks see different columns. Each sees the target.
-/
noncomputable section
namespace PrimeOrb.QuaternionScan.Two
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle.Unit
open Finset
set_option maxHeartbeats 1200000

def point (z p : Quad 1) : ℤ := if p = z then 1 else 0

theorem evaluate (z : Quad 1) (g : Quad 1 → ℤ) : pairing (point z) g = g z := by
  simp [pairing,point,ite_mul]

def p : Quad 1 := ((0,0),(0,0))
def q : Quad 1 := ((0,1),(0,1))

theorem points : read wedge p = 0 ∧ read swap q = 0 := by
  constructor
  · change (∑ i : Fin 2, ∑ j : Fin 2, ∑ _s : Fin 1, ∑ _t : Fin 1,
      eqv 0 i * alt i 0 * eqv 0 j * alt j 0) = 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [eqv,alt]
  · change (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ a : Fin 2, ∑ b : Fin 2,
      eqv 0 b * eqv 1 a * eqv 0 a * eqv 1 b) = 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [eqv]

theorem false_positive :
    (2 : ℕ) ≤ 2^(1/1 : ℕ) ∧ (∀ j, Binary (family j)) ∧
    (∀ a, |point p a| ≤ 1 ∧ |point q a| ≤ 1) ∧
    (∀ j, Through (scan (point p) (read (family j))) (balanced (point q) (read (family j))) 4) ∧
    (¬ Through (scan (point p) target) (balanced (point q) target) 4) ∧
    (∀ C, ¬ Separates C family) := by
  refine ⟨by decide, binary, ?_, ?_, ?_, fails⟩
  · intro a
    unfold point
    constructor <;> split <;> norm_num
  · intro j
    rw [both_iff,evaluate,evaluate]
    unfold family
    split
    · exact Or.inl points.1
    · exact Or.inr points.2
  · rw [both_iff,evaluate,evaluate]
    simp [target,p,q]

end PrimeOrb.QuaternionScan.Two
end

#print axioms PrimeOrb.QuaternionScan.Two.false_positive

