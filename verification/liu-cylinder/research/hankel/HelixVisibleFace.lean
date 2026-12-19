import HelixInstant

/-! The opening pair and one height per chosen axis determine that whole face. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



open Crossing
variable {ps : List ℕ}

/-- The two grids coincide for every sequence of steps in the selected directions. -/
def matchesOn (S : Set (Fin d)) (g h : GridRead d) : Prop :=
  ∀ j, (∀ i, j i ≠ 0 → i ∈ S) → g j = h j

theorem face_readings (hi : independent ps) (hN : 0 < N) {r s : Mark ps.length}
    (hr : r ∈ litMarks ps.length N) (hs : s ∈ litMarks ps.length N)
    (S : Set (Fin ps.length)) :
    matchesOn S (draw N r) (draw N s) ↔
    draw N r 0 = draw N s 0 ∧
      ∀ i ∈ S, pairMass (draw N r (oneAt i)) = pairMass (draw N s (oneAt i)) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),fun i hiS => congrArg pairMass (h (oneAt i) ?_)⟩
    intro l hl
    have he : l = i := by
      by_contra hn
      exact hl (by simp [oneAt,hn])
    exact he.symm ▸ hiS
  · rintro ⟨h0,h⟩ j hj
    exact equal_shift hi hN hr hs h0 (fun i hn =>
      axis_equal hi hN hr.1 hs.1 i (h i (hj i hn)))

theorem visible_face (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {u v : Fin (ps.length+2) → ℕ} (hu : u ∈ assignments (ps.length+2) m)
    (hv : v ∈ assignments (ps.length+2) m) (S : Set (Fin ps.length)) :
    matchesOn S (slotGrid k m u) (slotGrid k m v) ↔
      u 1 = v 1 ∧ ∀ i ∈ S, Fin.tail (Fin.tail u) i = Fin.tail (Fin.tail v) i := by
  have hN : 0 < 3^k*m := by positivity
  have hr := slot_live k hm h3 hu
  have hs := slot_live k hm h3 hv
  have hf := slot_first_iff hi k hm h3 hu hv
  constructor
  · intro h
    have hp := (face_readings hi hN hr hs S).mp h
    exact ⟨hf.mp hp.1,fun i he => axis_equal hi hN hr.1 hs.1 i (hp.2 i he)⟩
  · rintro ⟨h0,h⟩ j hj
    exact equal_shift hi hN hr hs (hf.mpr h0) (fun i hn => h i (hj i hn))

#print axioms face_readings
#print axioms visible_face
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
