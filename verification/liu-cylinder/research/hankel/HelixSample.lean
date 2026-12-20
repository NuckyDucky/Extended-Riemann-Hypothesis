import HelixThreeRise

/-! Two directions suffice to recover a missing scale from one ellipse on whole turns. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ} {M : ℕ}

theorem rise_ne (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (c : ℤ) (i : Fin ps.length) :
    sample c (draw N r) (nudge i 0) - sample c (draw N r) 0 ≠ 0 := by
  intro hc
  have h := first_rise hi hN hr c i
  rw [hc,mul_zero] at h
  omega

theorem same_size (hi : independent ps) (hN : 0 < N) (hM : 0 < M)
    {r s : Mark ps.length} (hr : r ∈ marks ps.length N) (hs : s ∈ marks ps.length M)
    (c : ℤ) {i j : Fin ps.length} (hne : i ≠ j)
    (he : sample c (draw N r) = sample c (draw M s)) : N = M := by
  have ha := square_rise hi hN hr c hne
  have hb := square_rise hi hM hs c hne
  rw [he] at ha
  have hne' : (sample c (draw M s) (nudge i (nudge j 0)) - sample c (draw M s) (nudge j 0)) -
       (sample c (draw M s) (nudge i 0) - sample c (draw M s) 0) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    exact (mul_ne_zero (by decide : (3:ℤ) ≠ 0) (rise_ne hi hM hs c j)) hb.symm
  have he' := mul_right_cancel₀ hne' (ha.trans hb.symm)
  have h := first_rise hi hN hr c i
  rw [he,he',first_rise hi hM hs c i] at h
  omega

theorem sample_injective (hi : independent ps) (hN : 0 < N) {r s : Mark ps.length}
    (hr : r ∈ litMarks ps.length N) (hs : s ∈ litMarks ps.length N)
    {c : ℤ} (hc : c ≠ 0) (he : sample c (draw N r) = sample c (draw N s)) :
    draw N r = draw N s := by
  have h0 := congrFun he 0
  rw [sample_formula hi hN hr.1,sample_formula hi hN hs.1,turns_zero,
    start_mass hi hN hr.1,start_mass hi hN hs.1] at h0
  have hz : draw N r 0 = draw N s 0 :=
    channels_determine ((start_mass hi hN hr.1).trans (start_mass hi hN hs.1).symm)
      (mul_left_cancel₀ hc (add_left_cancel h0))
  funext z
  apply equal_shift hi hN hr hs hz
  intro i _
  have ha := first_rise hi hN hr.1 c i
  rw [he] at ha
  exact_mod_cast mul_right_cancel₀ (rise_ne hi hN hs.1 c i) (ha.trans (first_rise hi hN hs.1 c i).symm)

#print axioms rise_ne
#print axioms same_size
#print axioms sample_injective
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
