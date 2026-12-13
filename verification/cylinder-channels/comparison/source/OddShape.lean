import OddMomentRecovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The real root from a dimensionless quotient

At unit coupling the first two moments are 2 and 10/3. Removing
the real square leaves A and B. A common complex change of scale
cancels in B/A². A coarse estimate picks the correct square root.
-/
namespace SuperZeta.Moments
open UnitSpectrum Real
noncomputable section

def first : ℝ := 2 - (dottie^2)⁻¹
def second : ℝ := 10/3 - (dottie^4)⁻¹
def shape : ℝ := second / first^2
def decode (r : ℝ) : ℝ := (√(2 - (3 + √(3/2 * (5-r)))⁻¹))⁻¹

theorem coarse_root : 1/2 < dottie^2 ∧ dottie^2 < 3/5 := by
  have hd := dottie_spec.1.1
  have hu : dottie ≤ 1 := dottie_spec.2.le.trans (cos_le_one _)
  have h := cos_bound (by rw [abs_of_pos hd]; exact hu : |dottie| ≤ 1)
  rw [abs_of_pos hd,← dottie_spec.2] at h
  have hl : 1 - dottie^2/2 ≤ dottie := one_sub_sq_div_two_le_cos.trans dottie_spec.2.ge
  constructor
  · by_contra! hf
    have h₁ : 3/4 ≤ dottie := by linarith
    nlinarith
  · by_contra! hf
    have h₁ : dottie ≤ 19/25 := by
      linarith [(abs_le.mp h).2, pow_le_one₀ hd.le hu (n:=4)]
    nlinarith

theorem first_range : 0 < first ∧ first < 1/3 := by
  have hd := dottie_spec.1.1
  rw [first,← one_div]
  have h₁ := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) coarse_root.1
  have h₂ := one_div_lt_one_div_of_lt (by positivity : 0 < dottie^2) coarse_root.2
  constructor <;> linarith

theorem shape_square : (first⁻¹ - 3)^2 = 3/2*(5-shape) := by
  have hf := first_range.1
  have he : second = 10/3 - (2-first)^2 := by
    unfold first second
    rw [sub_sub_cancel,inv_pow,← pow_mul]
  rw [shape,he]
  field_simp
  ring

theorem shape_decode : decode shape = dottie := by
  have h : 0 ≤ first⁻¹ - 3 := by
    have hh := one_div_lt_one_div_of_lt first_range.1 first_range.2
    rw [one_div first] at hh
    norm_num at hh
    linarith
  have hd := dottie_spec.1.1
  rw [decode,← shape_square,sqrt_sq h,add_sub_cancel,inv_inv,first,sub_sub_cancel,
    sqrt_inv,sqrt_sq hd.le,inv_inv]

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.coarse_root
#print axioms SuperZeta.Moments.first_range
#print axioms SuperZeta.Moments.shape_square
#print axioms SuperZeta.Moments.shape_decode
