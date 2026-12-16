import LiuMomentCorrection
import DottieFixedIntervals

/-! Certified rounding for the twelve-moment Chebyshev reconstruction.
The input pairs encode normalized moments and their new weights on the original
2^64 grid. Integer products and their sums are exact, followed by one division
per component. The final theorems separate arbitrary supplied pairs from the
mathematically defined floor of each exact complex input. -/

open Finset
open scoped ComplexConjugate

namespace QuarticModel.LiuMoments

open SuperZeta.StirlingCorrection DottieFixedIntervals
open private dottie_sharp_reflected_offset from DottieSharpCircleMoments

/-- A computable operation on two lists of twelve signed integer pairs. -/
def integerDot (m w : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  ((∑ j ∈ range 12, ((m j).1 * (w j).1 - (m j).2 * (w j).2)) / scale,
   (∑ j ∈ range 12, ((m j).1 * (w j).2 + (m j).2 * (w j).1)) / scale)

noncomputable section

def decode (u : ℤ × ℤ) : ℂ := ⟨(u.1 : ℝ) / scale, (u.2 : ℝ) / scale⟩

def pack (z : ℂ) : ℤ × ℤ := (⌊z.re * scale⌋, ⌊z.im * scale⌋)

private theorem component_error (x : ℝ) :
    |x - (⌊x * (scale : ℝ)⌋ : ℝ) / scale| ≤ 1 / (scale:ℝ) := by
  have h := Int.floor_le (x * (scale:ℝ))
  have h' := Int.lt_floor_add_one (x * (scale:ℝ))
  rw [abs_le, ← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ real_scale_pos,
    sub_le_iff_le_add, ← add_div, le_div_iff₀ real_scale_pos]
  constructor <;> linarith only [h,h']

theorem pack_error (z : ℂ) : ‖z - decode (pack z)‖ ≤ 2 / (scale:ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (component_error z.re) (component_error z.im)).trans_eq ?_
  ring

private theorem divide_ticks {a : ℤ} {x : ℝ} (h : x * (scale:ℝ) * scale = (a:ℝ)) :
    a / scale = ⌊x * (scale:ℝ)⌋ := by
  rw [← Int.mul_cast_floor_div_cancel_of_pos scale_pos, h, Int.floor_intCast]

theorem integerDot_eq (m w : ℕ → ℤ × ℤ) :
    integerDot m w = pack (∑ j ∈ range 12, decode (m j) * decode (w j)) := by
  have h : (scale:ℝ) ≠ 0 := real_scale_pos.ne'
  apply Prod.ext
  · apply divide_ticks
    rw [Complex.re_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro j _
    simp only [Complex.mul_re, decode, Int.cast_sub, Int.cast_mul]
    field_simp
  · apply divide_ticks
    rw [Complex.im_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro j _
    simp only [Complex.mul_im, decode, Int.cast_add, Int.cast_mul]
    field_simp

private theorem product_error {M W m w : ℂ} {e : ℝ} (he : 0 ≤ e)
    (hm : ‖M - m‖ ≤ e) (hw : ‖W - w‖ ≤ e)
    (hM : ‖M‖ ≤ 76000) (hW : ‖W‖ ≤ 8) :
    ‖M * W - m * w‖ ≤ e * 8 + (76000 + e) * e := by
  have hm' : ‖m‖ ≤ 76000 + e := by
    have hh := norm_sub_le M (M-m)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add hM hm)
  rw [show M * W - m * w = (M-m)*W + m*(W-w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hm hW (norm_nonneg _) he)
    (mul_le_mul hm' hw (norm_nonneg _) (by positivity))

def inputMoment (j : ℕ) : ℂ :=
  normalized archivedLatticeCoeff dottiePrefixEnd dottieSharpCenter j

/-- Supplied data qualify if the errors concern the final normalized moments
and the final transformed weights. A per-summand bound alone does not suffice. -/
theorem integer_twelve {d : ℂ} (hd : ‖d‖ ≤ 67/2048) (m w : ℕ → ℤ × ℤ)
    (hm : ∀ j < 12, ‖inputMoment j - decode (m j)‖ ≤ 2 / (scale:ℝ))
    (hw : ∀ j < 12, ‖weight 11 12 d j - decode (w j)‖ ≤ 2 / (scale:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (integerDot m w)‖ < 850 / 10^15 := by
  let e := 2 / (scale:ℝ)
  let A := reading 11 12 archivedLatticeCoeff dottiePrefixEnd dottieSharpCenter d
  let B := ∑ j ∈ range 12, decode (m j) * decode (w j)
  have he : 0 ≤ e := div_nonneg (by norm_num) real_scale_pos.le
  have hr : ‖A - B‖ ≤ 12 * (e * 8 + (76000 + e) * e) := by
    unfold A B reading
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 12, (e * 8 + (76000 + e) * e) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact product_error he (hm j hj') (hw j hj') (archived_normalized j)
          (archived_weight hd hj')
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  rw [integerDot_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans_lt ?_
  refine (add_lt_add_of_lt_of_le (archived_twelve hd)
    ((norm_sub_le_norm_sub_add_norm_sub A B _).trans (add_le_add hr (pack_error B)))).trans ?_
  norm_num [e, scale]

/-- Canonical mathematical input rounding. Computing these floors from
enclosures is a separate data-collection task. -/
def rounded (d : ℂ) : ℂ :=
  decode (integerDot (fun j ↦ pack (inputMoment j)) (fun j ↦ pack (weight 11 12 d j)))

theorem rounded_disk {w : ℂ} (hw : ‖w-dottieSharpCenter‖ ≤ 67/2048) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd w -
      rounded (w-dottieSharpCenter)‖ < 850 / 10^15 := by
  have he := integer_twelve hw (fun j ↦ pack (inputMoment j))
    (fun j ↦ pack (weight 11 12 (w-dottieSharpCenter) j))
    (fun _ _ ↦ pack_error _) (fun _ _ ↦ pack_error _)
  rw [add_sub_cancel] at he
  exact he

def completed (w : ℂ) : ℂ :=
  dottieSharpFactor w * rounded (w-dottieSharpCenter) +
    conj (dottieSharpFactor (1-conj w) * rounded ((1-conj w)-dottieSharpCenter))

/-- Completion factors stay exact and visible, including on the reflected side. -/
theorem rounded_circle {w : ℂ}
    (hw : w ∈ Metric.sphere (archivedRightCenter dottieHeight) (31/2048)) :
    ‖dottieSharpPrefix w - completed w‖ ≤
      (‖dottieSharpFactor w‖ + ‖dottieSharpFactor (1-conj w)‖) * (850 / 10^15) := by
  have hd := dottie_sharp_circle_offset hw
  have hd' : ‖(1-conj w)-dottieSharpCenter‖ ≤ 67/2048 := by rwa [dottie_sharp_reflected_offset]
  rw [dottie_sharp_prefix_eq_completed_dirichlet, completed, add_sub_add_comm, ← map_sub,
    ← mul_sub, ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj, norm_mul, norm_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (rounded_disk hd).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (rounded_disk hd').le (norm_nonneg _))

#print axioms pack_error
#print axioms integerDot_eq
#print axioms integer_twelve
#print axioms rounded_disk
#print axioms rounded_circle

end
end QuarticModel.LiuMoments
