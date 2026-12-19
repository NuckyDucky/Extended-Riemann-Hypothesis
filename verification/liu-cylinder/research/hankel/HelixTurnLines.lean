import HelixAvoidMany

/-! Along a whole turn the color stays fixed while each count varies affinely. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

def turns (z : Fin d → ℕ) (i : Fin d) := 3*z i

def sample (c : ℤ) (g : GridRead d) (z : Fin d → ℕ) : ℤ :=
  pairMass (g (turns z)) + c * pairDiff (g (turns z))

theorem sample_left (g : GridRead d) (z : Fin d → ℕ) :
    sample 2 g z = 3 * (g (turns z)).1 := by
  unfold sample pairMass pairDiff
  ring

theorem sample_right (g : GridRead d) (z : Fin d → ℕ) :
    sample (-1) g z = 3 * (g (turns z)).2 := by
  unfold sample pairMass pairDiff
  ring

theorem same_phase (x z : Fin d → ℕ) : chi (weight (x + turns z)) = chi (weight x) := by
  unfold weight
  rw [chi_prod,chi_prod]
  apply prod_congr rfl
  intro i _
  rw [← chi_mod,Pi.add_apply,turns,Nat.add_mul_mod_self_left,chi_mod]

theorem height_scale (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) :
    ∃ a : ℤ, 0 < a ∧ ∀ j, pairMass (draw N r j) = a * weight (r.1+j) := by
  have hshift := read_shift hi hN hr
  obtain ⟨b,c,hbc,_⟩ := hr
  have he : 0 < weight r.1*b*c := by rwa [hbc]
  have hw := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right he)
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right he)
  have hc := Nat.pos_of_mul_pos_left he
  refine ⟨2*(b:ℤ)*c,by positivity,fun j => ?_⟩
  apply mul_right_cancel₀ (show (weight r.1 : ℤ) ≠ 0 by positivity)
  rw [(hshift j).1,← hbc]
  push_cast
  ring

theorem sample_formula (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) (z : Fin ps.length → ℕ) :
    sample c (draw N r) z = pairMass (draw N r (turns z)) + c * firstDiff (draw N r) := by
  rw [sample,(read_shift hi hN hr _).2,same_phase,first_draw hi hN hr,atStart]

theorem weight_on_line (x z : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    weight (x + turns (Function.update z i n)) =
      (x i+3*n) * (∏ j ∈ univ.erase i, (x j+3*z j)) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [Pi.add_apply,turns,Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

#print axioms sample_left
#print axioms sample_right
#print axioms same_phase
#print axioms height_scale
#print axioms sample_formula
#print axioms weight_on_line
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
