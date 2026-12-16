import DottieMarkedHeight
import LiuAverageTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A choice of phase interval from the inverse Dottie height formula.
Only the analytic coordinate is used here. No existence of a periodic
orbit at an arbitrary ordinate is needed or inferred. -/
noncomputable section
namespace FieldTarget.LiuDottie
open SuperZeta.StirlingCorrection Real Set
/-- Exponent of our shifted Gaussian transform at the displacement from 1. -/
def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  ((T - u : ℝ) : ℂ) * (z - 1) + ((c * T : ℝ) : ℂ) / 2 * (z - 1)^2

theorem exp_phase (c T u : ℝ) (z : ℂ) :
    Complex.exp (phase c T u z) = LiuAverage.W (T - u) (c * T) (z - 1) := rfl

theorem phase_eq (c T u : ℝ) (z : ℂ) :
    phase c T u z = (z - 1) * (T - u) + c * T / 2 * (z - 1)^2 := by
  unfold phase
  push_cast
  ring

def step (x y : ℝ) := Real.log (‖(⟨x,y⟩ : ℂ)‖^320 / y^320)
def height (x y : ℝ) := dottieModulusHeight 320 1 (dottieLogModulus x y)

theorem winding {x y : ℝ} (hy : 0 < y) (hd : step x y ≠ 0) :
    height x y * step x y = 2 * Real.pi := by
  rw [height,height_from_marked_arrow 320 1 x hy,Nat.cast_one,mul_one]
  exact div_mul_cancel₀ _ hd

theorem change (c L u d : ℝ) (w : ℂ) :
    (phase c L (u+d) w).im = (phase c L u w).im - w.im*d := by
  simp [phase]
  ring

theorem calibrated {h : ℝ} (hh : 0 < h) :
    ∃ x : ℝ, 0 < x ∧ 0 < step x 1 ∧ height x 1 = h ∧ h * step x 1 = 2 * π := by
  let x := dottieFlankAtHeight 1 h
  have hx := dottieFlankAtHeight_pos one_pos hh
  have ha : dottieFlankHeight 1 x = h := dottieFlankHeight_inverse one_pos hh
  have hs : step x 1 = 160 * log (1 + (x/1)^2) := by
    rw [step,marked_arrow_log_increment 320 x one_pos,dottieLogModulus]
    push_cast
    ring
  have hp : 0 < step x 1 := by
    rw [hs]
    have hx' : 0 < x := hx
    exact mul_pos (by norm_num) (log_pos (lt_add_of_pos_right _ (by positivity)))
  have he : height x 1 = h := by
    rw [height,height_from_marked_arrow 320 1 x one_pos,Nat.cast_one,mul_one]
    change 2*π / step x 1 = h
    rw [hs]
    exact ha
  exact ⟨x,hx,hp,he,he ▸ winding one_pos hp.ne'⟩

private theorem align_pos (a h d : ℝ) (hh : 0 < h) (hd : h*d = 2*π) :
    ∃ v ∈ Icc 0 d, cos (a-h*v) = 1 := by
  let k := ⌊a / (2*π)⌋
  have hp : 0 < 2*π := by positivity
  have hlo : (k:ℝ) * (2*π) ≤ a := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhi : a < ((k:ℝ) + 1) * (2*π) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨(a-k*(2*π))/h, ⟨div_nonneg (sub_nonneg.mpr hlo) hh.le,
    (div_le_iff₀ hh).mpr (by linarith)⟩,?_⟩
  rw [mul_div_cancel₀ _ hh.ne',sub_sub_cancel,cos_int_mul_two_pi]

private theorem align (a h d : ℝ) (hh : h ≠ 0) (hd : |h| * d = 2*π) :
    ∃ v ∈ Icc 0 d, cos (a-h*v) = 1 := by
  rcases lt_or_gt_of_ne hh with hn|hp
  · rw [abs_of_neg hn] at hd
    obtain ⟨v,hv,he⟩ := align_pos (-a) (-h) d (neg_pos.mpr hn) hd
    exact ⟨v,hv,by rw [← cos_neg,show -(a-h*v) = -a- -h*v by ring,he]⟩
  · rw [abs_of_pos hp] at hd
    exact align_pos a h d hp hd

/-- A complete marked turn finds a cosine maximum. A short one-sided interval
following it stays above κ by the Lipschitz estimate for cosine. -/
theorem widths (c : ℝ) (z : ℂ) {κ : ℝ} (hk : κ < 1) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ, (z.im = 0 → A.arg = 0) →
      ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), κ ≤ cos (A.arg + (phase c T u z).im) := by
  by_cases hz : z.im = 0
  · refine ⟨1,1,one_pos,one_pos,fun A harg T t => ⟨t,le_rfl,le_rfl,fun u _ => ?_⟩⟩
    simpa [phase, harg hz, hz, pow_two] using hk.le
  have hp := abs_pos.mpr hz
  obtain ⟨x,_,hd,_,hturn⟩ := calibrated hp
  let ℓ := (1-κ)/|z.im|
  have hℓ : 0 < ℓ := div_pos (sub_pos.mpr hk) hp
  refine ⟨step x 1 + ℓ,ℓ,add_pos hd hℓ,hℓ,fun A _ T t => ?_⟩
  obtain ⟨v,⟨hv,hv'⟩,he⟩ := align (A.arg + (phase c T t z).im) z.im _ hz hturn
  refine ⟨t+v,by linarith,by linarith,fun u hu => ?_⟩
  have hzero : cos (A.arg + (phase c T (t+v) z).im) = 1 := by
    rw [change, ← add_sub_assoc,he]
  have hlin : (phase c T u z).im = (phase c T (t+v) z).im - z.im * (u-(t+v)) := by
    simpa only [show t+v+(u-(t+v)) = u by ring] using change c T (t+v) (u-(t+v)) z
  have hdiff : |cos (A.arg + (phase c T (t+v) z).im) - cos (A.arg + (phase c T u z).im)| ≤ 1-κ := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [hlin,add_sub_add_left_eq_sub,sub_sub_cancel,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu.2) hp.le).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  rw [hzero] at hdiff
  linarith [(abs_le.mp hdiff).2]

end FieldTarget.LiuDottie
#print axioms FieldTarget.LiuDottie.widths
