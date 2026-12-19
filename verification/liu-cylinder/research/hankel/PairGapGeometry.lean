import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
The normalized pair polynomial reaches the unit circle only at one.
This includes the case of purely imaginary lifts of exceptional real zeros.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap

open Complex
open scoped ComplexConjugate

def kernel (z w : ℂ) := 1 - (z-w)^2

theorem kernel_sq (v : ℂ) :
    ‖1-v^2‖^2 = (1+v.im^2)^2 - v.re^2*(2-2*v.im^2-v.re^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, sub_re, sub_im, mul_re, mul_im, one_re, one_im]
  ring

theorem within {v : ℂ} (hv : ‖v‖ ≤ 1/4) :
    0 < 2-2*v.im^2-v.re^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith [sq_nonneg v.re]

theorem diff_norm {z w : ℂ} (hz : ‖z‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8) :
    ‖z-w‖ ≤ 1/4 := (norm_sub_le z w).trans (by linarith)

theorem kernel_bound {z w : ℂ} (hz : ‖z‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8) :
    ‖kernel z w‖ ≤ 1+(z.im-w.im)^2 := by
  have h := mul_nonneg (sq_nonneg (z-w).re) (within (diff_norm hz hw)).le
  unfold kernel
  have h' := kernel_sq (z-w)
  rw [sub_im] at h' h
  nlinarith [sq_nonneg (z.im-w.im)]

def growth (b : ℝ) := 1+4*b^2

theorem growth_ge (b : ℝ) : 1 ≤ growth b := by
  unfold growth
  nlinarith [sq_nonneg b]

theorem extremal {z w : ℂ} {b : ℝ}
    (hz : ‖z‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8)
    (hzi : z.im^2 ≤ b^2) (hwi : w.im^2 ≤ b^2)
    (htop : growth b ≤ ‖kernel z w‖) :
    w = conj z ∧ z.im^2 = b^2 := by
  have hl : 4*b^2 ≤ (z.im-w.im)^2 := by
    unfold growth at htop
    linarith [kernel_bound hz hw]
  have he : w.im = -z.im := by nlinarith [sq_nonneg (z.im+w.im)]
  have hb : z.im^2 = b^2 := by rw [he] at hl; nlinarith
  have hd : ‖kernel z w‖ = 1+(z.im-w.im)^2 := by
    apply le_antisymm (kernel_bound hz hw)
    unfold growth at htop
    nlinarith [sq_nonneg (z.im+w.im)]
  unfold kernel at hd
  have hk := kernel_sq (z-w)
  rw [hd, sub_im] at hk
  have hp := within (diff_norm hz hw)
  rw [sub_im] at hp
  have hzero : (z-w).re = 0 := by
    by_contra h
    linarith [mul_pos (sq_pos_of_ne_zero h) hp]
  rw [sub_re] at hzero
  exact ⟨Complex.ext (by rw [conj_re]; linarith) (by rw [conj_im, he]),hb⟩

theorem matched {z : ℂ} {b : ℝ} (hb : z.im^2 = b^2) :
    kernel z (conj z) = (growth b : ℂ) := by
  unfold kernel growth
  apply Complex.ext <;>
    simp only [pow_two, sub_re, sub_im, mul_re, mul_im, one_re, one_im, conj_re,
      conj_im, ofReal_re, ofReal_im]
  · nlinarith
  · ring

theorem strict_or_top {z w : ℂ} {b : ℝ}
    (hz : ‖z‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8)
    (hzi : z.im^2 ≤ b^2) (hwi : w.im^2 ≤ b^2) :
    ‖kernel z w‖ < growth b ∨ kernel z w = (growth b : ℂ) := by
  rcases lt_or_ge ‖kernel z w‖ (growth b) with h|h
  · exact .inl h
  obtain ⟨rfl,hb⟩ := extremal hz hw hzi hwi h
  exact .inr (matched hb)

end FieldTarget.CylinderThesis.PairGap
