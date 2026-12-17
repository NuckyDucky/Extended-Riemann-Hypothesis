import DottieSlice
import LiuDottieDepth

/-! When the reference follows the imaginary axis, the height rule
distinguishes the two original flanks among all points of the fixed-reference
sphere. The scalar phase row itself is independent of this choice. -/
noncomputable section
namespace FieldTarget.Spire
open Set Real SuperZeta.StirlingCorrection

/-- Also excludes a transverse limit along a chosen subsequence of cap visits. -/
theorem phase_slice (L : H) (z : H × H) (f : ℕ → ℕ)
    (h : Filter.Tendsto (fun n : ℕ => (step L)^[f n] (1,1)) Filter.atTop (nhds z)) :
    inSlice L z := by
  have hc : IsClosed {w : H × H | inSlice L w} :=
    (isClosed_eq (continuous_const.mul continuous_fst) (continuous_fst.mul continuous_const)).inter
      (isClosed_eq (continuous_const.mul continuous_snd) (continuous_snd.mul continuous_const))
  exact hc.mem_of_tendsto h (Filter.Eventually.of_forall fun n => cap_slice L (f n))

set_option maxRecDepth 4096 in
/-- The equality of increments uses the same norm in the numerator.
Changing the length of the reference changes the denominator. -/
theorem same_ruler {a y j k : ℝ} (ha : 0 < a) (hy : 0 < y) :
    2*π / log (a^320 / (√(y^2+j^2+k^2))^320) =
      2*π / log (a^320 / y^320) ↔ j = 0 ∧ k = 0 := by
  constructor
  · intro h
    have hs : 0 < √(y^2+j^2+k^2) := by positivity
    have he : log (a^320 / (√(y^2+j^2+k^2))^320) = log (a^320 / y^320) := by
      rw [div_eq_mul_inv,div_eq_mul_inv] at h
      exact inv_injective (mul_left_cancel₀ (by positivity : 2*π ≠ 0) h)
    rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_pow,log_pow,log_pow] at he
    have he' := Real.log_injOn_pos hs hy (show log (√(y^2+j^2+k^2)) = log y by
      norm_num at he
      linarith)
    have hh := Real.sq_sqrt (show 0 ≤ y^2+j^2+k^2 by positivity)
    rw [he'] at hh
    exact ⟨by nlinarith [sq_nonneg k], by nlinarith [sq_nonneg j]⟩
  · rintro ⟨rfl,rfl⟩
    simp [Real.sqrt_sq hy.le]

theorem moving_height (x j k : ℝ) (h : x^2+j^2+k^2 = archivedDottieFlank^2) :
    let y := archivedDottieMidIm
    2*π / log (‖radial x y j k‖^320 / (√(y^2+j^2+k^2))^320) =
      dottieHeight ↔ j = 0 ∧ k = 0 := by
  have hy : 0 < archivedDottieMidIm := by norm_num [archivedDottieMidIm]
  have hp : 0 < ‖radial x archivedDottieMidIm j k‖ := by
    rw [norm_pos_iff]
    intro e
    exact hy.ne' (congrArg (fun q : H => q.imI) e)
  rw [← sphere_height x j k h]
  exact same_ruler hp hy

/-- At the new, higher scalar cutoffs the same 640-step restriction holds. -/
theorem selected_planar {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/10^7) (j k : ℝ)
    (z : H × H)
    (h : (step (radial (Calibration.select δ) archivedDottieMidIm j k))^[640] z = z) :
    inSlice (radial (Calibration.select δ) archivedDottieMidIm j k) z := by
  obtain ⟨hx,hb,_⟩ := Calibration.selected hd hδ
  refine relative_return _ _ j k hx.ne' (by norm_num [archivedDottieMidIm]) 320
    (by decide) ?_ z h
  norm_num [archivedDottieFlank,dottieFlankWidth,archivedDottieMidIm,abs_of_pos hx] at hb ⊢
  linarith

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.phase_slice
#print axioms FieldTarget.Spire.moving_height
#print axioms FieldTarget.Spire.selected_planar
