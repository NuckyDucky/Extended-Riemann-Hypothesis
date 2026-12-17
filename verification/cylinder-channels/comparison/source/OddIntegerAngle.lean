import OddCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing a root with the integer endpoint of its own level

The earlier half-integer comparison bounded the deficit by a multiple
of 1/n². At the integer endpoint only the angular displacement and
the height remain. The angle inequality below fixes the sign even
for the first conjugate pair.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real
noncomputable section

def endpoint (n : ℕ) : ℝ := π * ((n:ℝ) + 1)

private theorem exp_bounds : 83/25 < exp (6/5) ∧ exp (6/5) < 10/3 := by
  have h : exp (6/5)^5 = exp 1^6 := by
    rw [← exp_nat_mul,← exp_nat_mul]
    norm_num
  have hl : (83/25:ℝ)^5 < exp (6/5)^5 := by
    rw [h]
    exact lt_of_lt_of_le (by norm_num : (83/25:ℝ)^5 < (2.7182818283:ℝ)^6)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)
  have hu : exp (6/5)^5 < (10/3:ℝ)^5 := by
    rw [h]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 6) (by norm_num)
  constructor
  · by_contra! hf
    exact hl.not_ge (pow_le_pow_left₀ (exp_pos _).le hf 5)
  · by_contra! hf
    exact hu.not_ge (pow_le_pow_left₀ (by norm_num) hf 5)

private theorem level_start : level (6/5) < 2*π := by
  have he : 3/10 ≤ exp (-(6/5)) ∧ exp (-(6/5)) ≤ 1/3 := by
    rw [exp_neg,← one_div]
    constructor
    · rw [le_div_iff₀ (exp_pos _)]
      linarith [exp_bounds.2]
    · rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [exp_bounds.1]
  have ha : 3/4 ≤ a (6/5) := by
    rw [a,le_div_iff₀ (sinh_pos_iff.mpr (by norm_num)),sinh_eq]
    linarith [he.1,exp_bounds.2]
  have hc : cosh (6/5) ≤ 2 := by rw [cosh_eq]; linarith [he.2,exp_bounds.2]
  have hs : sin (θ (6/5)) ≤ 3/4 := by
    rw [θ,sin_arccos]
    apply (sqrt_le_iff).mpr
    exact ⟨by norm_num,by nlinarith⟩
  have hu : θ (6/5) ≤ π := arccos_le_pi _
  have hprod := mul_le_mul_of_nonneg_left hs (cosh_pos (6/5)).le
  unfold level
  linarith [pi_gt_three]

theorem height_lower (n : ℕ) : 6/5 < levelHeight n := by
  obtain ⟨ht,he⟩ := levelHeight_spec n
  by_contra! hf
  have h : level (levelHeight n) < 2 * π :=
    (level_strictMonoOn.monotoneOn ht (show (0:ℝ) < 6/5 by norm_num) hf).trans_lt level_start
  rw [he] at h
  nlinarith [pi_pos, Nat.cast_nonneg (α:=ℝ) n]

private theorem cosh_bound {t : ℝ} (ht : 6/5 < t) : cosh t < t*sinh t := by
  have hl : 83/25 < exp t := exp_bounds.1.trans (exp_lt_exp.mpr ht)
  have hh : cosh t < 6/5 * sinh t := by
    rw [cosh_eq,sinh_eq,exp_neg]
    have h : 11*(exp t)⁻¹ < exp t := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
      nlinarith
    linarith
  exact hh.trans (mul_lt_mul_of_pos_right ht (sinh_pos_iff.mpr (by linarith)))

theorem angle_product (n : ℕ) :
    0 ≤ endpoint n - x (levelHeight n) ∧
    (endpoint n - x (levelHeight n))*x (levelHeight n) < (levelHeight n)^2 := by
  let t := levelHeight n
  obtain ⟨ht,hl⟩ := levelHeight_spec n
  change 2*(θ t+x t)-π = _ at hl
  have hd : endpoint n - x t = θ t-π/2 := by unfold endpoint; linarith
  have hs : 0 < sinh t := sinh_pos_iff.mpr ht
  have ha : 0 < a t := div_pos ht hs
  have hb : a t < 1 := (div_lt_one hs).mpr (self_lt_sinh_iff.mpr ht)
  have hθ : 0 ≤ θ t-π/2 := sub_nonneg.mpr (pi_div_two_le_arccos.mpr (by linarith))
  have hu : θ t-π/2 < π/2 := by
    have h : θ t < π := arccos_lt_pi.mpr (by linarith)
    linarith
  have hcos : 0 < cos (θ t-π/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hu⟩
  have h := mul_le_mul_of_nonneg_right (le_tan hθ hu) hcos.le
  rw [tan_mul_cos hcos.ne',cos_sub_pi_div_two,sin_sub_pi_div_two,
    show cos (θ t) = -a t from cos_arccos (by linarith) (by linarith),neg_neg] at h
  rw [hd]
  refine ⟨hθ, ?_⟩
  calc
    _ = cosh t * ((θ t-π/2)*sin (θ t)) := by change _ * (cosh t * sin (θ t)) = _; ring
    _ ≤ cosh t * a t := mul_le_mul_of_nonneg_left h (cosh_pos _).le
    _ < (t*sinh t) * a t := mul_lt_mul_of_pos_right (cosh_bound (height_lower n)) ha
    _ = t^2 := by rw [a]; field_simp

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.height_lower
#print axioms SuperZeta.RelativeSeries.angle_product
