import HelixRestriction

/-! At fixed positive height one forward step measures the chosen factor exactly. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Crossing
variable {ps : List ℕ}

theorem read_rise (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (i : Fin ps.length) :
    (r.1 i : ℤ) * (pairMass (draw N r (oneAt i)) - 2*N) = 2*N := by
  obtain ⟨a,e,_,hf,hm,rfl⟩ := from_mark hi hN hr
  rw [draw_eq hi hf e hm]
  change ((liftExp e i : ℕ) : ℤ) *
    (mass (scale ps (oneAt i) * (scale ps e*a)) - 2*N) = 2*N
  rw [one_step,← hm,liftExp,Nat.cast_add,Nat.cast_one]
  exact axis_rise hi hf e i

theorem axis_equal (hi : independent ps) (hN : 0 < N) {r s : Mark ps.length}
    (hr : r ∈ marks ps.length N) (hs : s ∈ marks ps.length N) (i : Fin ps.length)
    (he : pairMass (draw N r (oneAt i)) = pairMass (draw N s (oneAt i))) :
    r.1 i = s.1 i := by
  have ha := read_rise hi hN hr i
  have hb := read_rise hi hN hs i
  rw [he] at ha
  have hne : pairMass (draw N s (oneAt i)) - 2*N ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    omega
  exact_mod_cast mul_right_cancel₀ hne (ha.trans hb.symm)

#print axioms read_rise
#print axioms axis_equal
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
