import PrimeOrbScales29
import PrimeOrbOccupancy29

/-!
# Integer width distributions in the four-site problem

The choice of scale uses only the second internal width of each term.
The estimate holds without saturating the legal budget.
-/
noncomputable section
namespace PrimeOrb.Rectangle
open Finset Filter FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing

set_option maxHeartbeats 850000
variable {w r B C : ℕ}

theorem even_scale_bound (t : Term w) {i : ℕ} (hi : i ≤ w) :
    load t (2*i) ≤ 4^(w - Occupancy.dist i t.v) := by
  have width := t.width
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  unfold Occupancy.dist
  rcases le_total t.v i with h|h
  · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem even_scale (hw : 0 < w) (t : Fin r → Term w) (hr : r ≤ w) :
    ∃ i ≤ w, 12*(∑ j, load (t j) (2*i)) + 8 ≤ 11*2^(2*w) := by
  obtain ⟨i,hi,e⟩ := Occupancy.geometric (fun j => (t j).v)
    (fun j => by have := (t j).width; omega) hr hw
  refine ⟨i,hi,?_⟩
  rw [pow_mul]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 12
    (sum_le_sum (fun j _ => even_scale_bound (t j) hi))) 8).trans e

/-- Exact signed annihilation, uniform in the list, with no structural
hypothesis on the width distribution or the signs. -/
theorem up_to_width (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : r ≤ w) : Separates 33 t := by
  obtain ⟨i,hi,e⟩ := even_scale hw t hr
  exact scale_power hw (s := 2*i) (by omega) t ht (by decide) (by omega)

theorem wide_faces (hw : 0 < w) (t : Fin r → Term w)
    (ht : ∀ j, Faces (B*w) (t j)) (hr : r ≤ w) :
    Separates (11*(3+2*B)) t := by
  obtain ⟨i,hi,e⟩ := even_scale hw t hr
  let p := (3+2*B)*w
  have hp : 0 < p := by unfold p; positivity
  apply scale hw (s := 2*i) (by omega) t ht (show 0 < 11*p by positivity)
    (by rw [mul_assoc 11]; exact Nat.le_succ _)
  have rate : 3*w+2*(B*w) = p := by unfold p; ring
  rw [rate,show 11*p+p = p*12 by ring,mul_assoc p 12, mul_comm 11 p,mul_assoc p 11]
  apply Nat.mul_le_mul_left
  omega

end PrimeOrb.Rectangle
end
#print axioms PrimeOrb.Rectangle.even_scale
#print axioms PrimeOrb.Rectangle.up_to_width
#print axioms PrimeOrb.Rectangle.wide_faces
