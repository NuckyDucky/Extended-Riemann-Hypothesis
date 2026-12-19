import HelixAffine

/-! A mixed difference reveals the axis entry even without the opening height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

def nudge (i : Fin d) (z : Fin d → ℕ) := Function.update z i (z i+1)

theorem full_rise (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) (i : Fin ps.length) (z : Fin ps.length → ℕ) :
    ((r.1 i : ℤ)+3*z i)*(sample c (draw N r) (nudge i z) - sample c (draw N r) z) =
      3 * pairMass (draw N r (turns z)) := by
  obtain ⟨a,_,ha⟩ := height_scale hi hN hr
  have he := weight_on_line r.1 z i (z i)
  rw [Function.update_eq_self] at he
  rw [sample_formula hi hN hr,sample_formula hi hN hr,ha,ha,nudge,weight_on_line,he]
  push_cast
  ring

theorem start_mass (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) :
    pairMass (draw N r 0) = 2 * (N:ℤ) := by
  exact grid_start_mass (show draw N r ∈ grids ps N by
    rw [grids_image hi hN]
    exact ⟨r,hr,rfl⟩)

theorem turns_zero : turns (0 : Fin d → ℕ) = 0 := by ext; simp [turns]

theorem first_rise (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) (i : Fin ps.length) :
    (r.1 i : ℤ)*(sample c (draw N r) (nudge i 0) - sample c (draw N r) 0) =
      6 * N := by
  have he := full_rise hi hN hr c i 0
  rw [turns_zero,start_mass hi hN hr] at he
  simpa [← mul_assoc] using he

theorem square_rise (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) {i j : Fin ps.length} (hne : i ≠ j) :
    (r.1 i : ℤ) *
      ((sample c (draw N r) (nudge i (nudge j 0)) - sample c (draw N r) (nudge j 0)) -
       (sample c (draw N r) (nudge i 0) - sample c (draw N r) 0)) =
      3 * (sample c (draw N r) (nudge j 0) - sample c (draw N r) 0) := by
  have ha := full_rise hi hN hr c i (nudge j 0)
  have hb := full_rise hi hN hr c i 0
  have he : nudge j 0 i = 0 := by simp [nudge,hne]
  rw [he] at ha
  simp only [Pi.zero_apply,Nat.cast_zero,mul_zero,add_zero] at ha hb
  have hc := sample_formula hi hN hr c (nudge j 0)
  have hd := sample_formula hi hN hr c 0
  rw [mul_sub,ha,hb]
  rw [hc,hd]
  ring

#print axioms full_rise
#print axioms first_rise
#print axioms square_rise
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
