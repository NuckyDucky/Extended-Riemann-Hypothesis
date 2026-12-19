import HelixTurnLines

/-! If the same scalar agrees twice along a line of whole turns, it agrees everywhere on that line. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

theorem sample_affine (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) (z : Fin ps.length → ℕ) (i : Fin ps.length) :
    ∃ a b : ℤ, ∀ n : ℕ, sample c (draw N r) (Function.update z i n) = a * n + b := by
  obtain ⟨h,_,hh⟩ := height_scale hi hN hr
  let q : ℤ := (∏ j ∈ univ.erase i, (r.1 j+3*z j) : ℕ)
  refine ⟨3*h*q,h*r.1 i*q+c*firstDiff (draw N r),fun n => ?_⟩
  rw [sample_formula hi hN hr,hh,weight_on_line]
  dsimp only [q]
  push_cast
  ring

theorem affine_two {a b c e : ℤ} {r s : ℕ} (hr : a*r+b = c*r+e)
    (hs : a*s+b = c*s+e) (n : ℕ) : r = s ∨ a*n+b = c*n+e := by
  have hp : (a-c)*((r:ℤ)-s) = 0 := by linarith only [hr,hs]
  rcases mul_eq_zero.mp hp with h|h
  · have he := sub_eq_zero.mp h
    rw [he] at hr ⊢
    right
    exact congrArg (c*n + ·) (add_left_cancel hr)
  · left
    exact_mod_cast sub_eq_zero.mp h

theorem sample_two (hi : independent ps) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {r s : Mark ps.length} (hr : r ∈ marks ps.length N) (hs : s ∈ marks ps.length M)
    (c : ℤ) (z : Fin ps.length → ℕ) (i : Fin ps.length) (a b : ℕ)
    (ha : sample c (draw N r) (Function.update z i a) =
      sample c (draw M s) (Function.update z i a))
    (hb : sample c (draw N r) (Function.update z i b) =
      sample c (draw M s) (Function.update z i b)) :
    a = b ∨ sample c (draw N r) z = sample c (draw M s) z := by
  obtain ⟨p,q,h⟩ := sample_affine hi hN hr c z i
  obtain ⟨x,y,g⟩ := sample_affine hi hM hs c z i
  rw [h,g] at ha hb
  have he := affine_two ha hb (z i)
  rw [← h,← g,Function.update_eq_self] at he
  exact he

#print axioms sample_affine
#print axioms sample_two
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
