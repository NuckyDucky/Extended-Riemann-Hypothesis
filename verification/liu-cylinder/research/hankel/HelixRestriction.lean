import HelixAlong

/-! Equal opening and equal moved entries force equality for every offset on that face. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

theorem live_weight {r : Mark d} (hr : r ∈ litMarks d N) : chi (weight r.1) ≠ 0 := by
  have h : chi (weight r.1) * r.2 * r.2 ≠ 0 := hr.2
  exact left_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem live_mass {r : Mark d} (hr : r ∈ litMarks d N) : (weight r.1 : ℤ) ≠ 0 := by
  have hn : weight r.1 ≠ 0 := by
    intro e
    exact live_weight hr (by rw [e];decide)
  exact_mod_cast hn

theorem equal_shift (hi : independent ps) (hN : 0 < N) {r s : Mark ps.length}
    (hr : r ∈ litMarks ps.length N) (hs : s ∈ litMarks ps.length N)
    (hz : draw N r 0 = draw N s 0)
    {j : Fin ps.length → ℕ} (hx : ∀ i, j i ≠ 0 → r.1 i = s.1 i) :
    draw N r j = draw N s j := by
  have hc := move_cross hx
  obtain ⟨ha,hd⟩ := read_shift hi hN hr.1 j
  obtain ⟨hb,he⟩ := read_shift hi hN hs.1 j
  apply channels_determine
  · have hw : (weight (r.1+j) : ℤ)*weight s.1 = (weight (s.1+j) : ℤ)*weight r.1 := by
      exact_mod_cast hc
    apply mul_right_cancel₀ (mul_ne_zero (live_mass hr) (live_mass hs))
    rw [← mul_assoc,ha,mul_comm (weight r.1 : ℤ) (weight s.1 : ℤ),
        ← mul_assoc (pairMass (draw N s j)),hb,mul_assoc,mul_assoc,hw]
    ac_rfl
  · have hw := congrArg chi hc
    rw [chi_mul,chi_mul] at hw
    have h0 : firstDiff (draw N r) = firstDiff (draw N s) := by
      unfold firstDiff
      rw [hz]
    rw [first_draw hi hN hr.1,first_draw hi hN hs.1,atStart,atStart] at h0
    rw [hd,he]
    apply mul_left_cancel₀ (live_weight hs)
    calc
      _ = chi (weight (r.1+j)) * chi (weight s.1) * r.2 := by ring
      _ = chi (weight (s.1+j)) * (chi (weight r.1) * r.2) := by rw [hw,mul_assoc]
      _ = _ := by rw [h0];ring

#print axioms live_weight
#print axioms equal_shift
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
