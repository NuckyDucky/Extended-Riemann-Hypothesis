import DottieFlank
import DottieMarkedHeight

/-! Keep apart the complex lift, a quaternion state and a radial
extension of the marked-arrow length. -/
noncomputable section
namespace FieldTarget.Spire
open Real Set SuperZeta.StirlingCorrection

theorem archived_return {x : ℝ}
    (hx : x ∈ Icc (archivedDottieFlank - dottieFlankWidth)
      (archivedDottieFlank + dottieFlankWidth)) (right : Bool) (z : H × H)
    (h : (step (put (dottieWitnessLift right x)))^[640] z = z) :
    plane z.1 ∧ plane z.2 := by
  have ha : 0 < x := by
    have := hx.1
    norm_num [archivedDottieFlank,dottieFlankWidth] at this
    linarith
  have hb := hx.2
  norm_num [archivedDottieFlank,dottieFlankWidth] at hb
  refine flank_planar (if right then x else -x) archivedDottieMidIm
    (by split <;> simp [ha.ne']) (by norm_num [archivedDottieMidIm]) 320
    (by decide) ?_ z h
  split <;> norm_num [archivedDottieMidIm,abs_of_pos ha] <;> linarith

theorem axis_has_no_clock (y : ℝ) :
    dottieLogModulus 0 y = 0 ∧
      ∀ t : ℝ, t * (320 * dottieLogModulus 0 y) ≠ 2*π := by
  simp [dottieLogModulus,Real.pi_ne_zero]

/-- The whole upper part of the first family, including the archived axis. -/
theorem ring_from_mid {y : ℝ} (lo : archivedDottieMidIm ≤ y) (hi : y < π/2) :
    ∃ r ∈ Ioo (π/4) (π/2), level r = y := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d4
  have hs : 707/1000 < sin (π/4) := by
    rw [Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hr : rise (π/4) = π/4 := by
    rw [rise,Real.cos_pi_div_four,← Real.sin_pi_div_four,div_mul_cancel₀ _ (by linarith)]
  have he : 2.18 < Real.exp (π/4) := by
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.785 by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    exact lt_of_lt_of_le (by linarith : 2.18 < Real.exp 0.785)
      (Real.exp_le_exp.mpr (by linarith))
  have h₁ : level (π/4) < archivedDottieMidIm := by
    rw [level,hr,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),
      div_lt_iff₀ (by linarith : 0 < sin (π/4))]
    have hj := mul_lt_mul_of_pos_right he (by linarith : 0 < sin (π/4))
    unfold archivedDottieMidIm
    linarith
  have ha := h₁.trans_le lo
  have h₂ : y < level (π/2) := by simpa [level,rise] using hi
  have hc : ContinuousOn level (Icc (π/4) (π/2)) := by
    intro x hx
    have ht := Real.sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [hx.1])
      (by linarith [hx.2])
    apply ContinuousAt.continuousWithinAt
    unfold level rise
    fun_prop (disch := exact ht.ne')
  obtain ⟨r,hr',hey⟩ := intermediate_value_Icc (show π/4 ≤ π/2 by linarith) hc
    (show y ∈ Icc _ _ from ⟨ha.le,h₂.le⟩)
  refine ⟨r,⟨lt_of_le_of_ne hr'.1 ?_,lt_of_le_of_ne hr'.2 ?_⟩,hey⟩
  · rintro rfl
    exact ha.ne hey
  · rintro rfl
    exact h₂.ne hey.symm

theorem ring_at_mid :
    ∃ r ∈ Ioo (π/4) (π/2), level r = archivedDottieMidIm :=
  ring_from_mid le_rfl (by unfold archivedDottieMidIm; linarith [Real.pi_gt_three])

/-- With fixed reference axis y, the marked arrow sees only the distance
in the remaining three real directions. -/
def radial (x y j k : ℝ) : H := ⟨x,y,j,k⟩

theorem arrow_sphere (x y j k b : ℝ) (hy : 0 < y) (h : x^2+j^2+k^2 = b^2)
    (p : ℕ) :
    log (‖radial x y j k‖^p / y^p) = (p:ℝ)*dottieLogModulus b y := by
  have hs : ‖radial x y j k‖ = ‖(⟨b,y⟩ : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Complex.sq_norm]
    simp [radial,Quaternion.normSq_def',Complex.normSq_apply]
    nlinarith
  rw [hs,marked_arrow_log_increment p b hy]

theorem sphere_height (x j k : ℝ) (h : x^2+j^2+k^2 = archivedDottieFlank^2) :
    2*π / log (‖radial x archivedDottieMidIm j k‖^320 / archivedDottieMidIm^320)
      = dottieHeight := by
  have hy : 0 < archivedDottieMidIm := by norm_num [archivedDottieMidIm]
  have he := height_from_marked_arrow 320 1 archivedDottieFlank hy
  rw [dottie_archived_height_from_modulus,dottie_height_at_archived_flank,
    marked_arrow_log_increment 320 archivedDottieFlank hy] at he
  rw [arrow_sphere _ _ _ _ _ hy h]
  simpa using he.symm

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.archived_return
#print axioms FieldTarget.Spire.axis_has_no_clock
#print axioms FieldTarget.Spire.ring_at_mid
#print axioms FieldTarget.Spire.sphere_height
