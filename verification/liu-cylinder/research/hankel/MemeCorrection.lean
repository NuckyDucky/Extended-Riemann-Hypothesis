import QuarticWalk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
A closed correction on the principal branch. Its truncations use exactly
the central binomial weights of the original quartet normalization.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme Set Filter Topology Real Finset

def residual := π - piHat
def exactValue : ℝ := piHat + arcsin (sin piHat)
def exactInput : ℝ := rightInput exactValue

theorem tiny : 0 < residual ∧ residual < 8.683 / 10^20 := by
  unfold residual
  constructor <;> linarith only [anchor.1,anchor.2]

theorem exact_correction : arcsin (sin piHat) = residual := by
  rw [← sin_pi_sub piHat]
  exact arcsin_sin (by linarith only [piHat_bounds.2,pi_bounds.1])
    (by linarith only [piHat_bounds.1,pi_bounds.2])

theorem closed_ordinate : exactValue = π := by
  rw [exactValue,exact_correction,residual]
  ring

theorem closed_input : upper exactInput = π ∧
    2.2636040061208/10^19 < exp 1 - exactInput ∧
    exp 1 - exactInput < 2.2636040061210/10^19 := by
  rw [exactInput, closed_ordinate]
  exact right_pi

theorem closed_stirling : 4 * exp (-StirlingCorrection.laplace 1) = exactValue := by
  have h := binomialPi_corrected (n := 1) (by decide)
  norm_num [binomialPi,Barnes.B,Nat.centralBinom,Nat.choose] at h
  rw [closed_ordinate]
  linarith

theorem B_pos (m : ℕ) : 0 < Barnes.B m := by
  have := Nat.centralBinom_pos m
  unfold Barnes.B
  positivity

theorem B_zero : Barnes.B 0 = 1 := by norm_num [Barnes.B,Nat.centralBinom,Nat.choose]

theorem B_step (m : ℕ) : ((2:ℝ)*m+2)*Barnes.B (m+1) = (2*m+1)*Barnes.B m := by
  rw [Barnes.B_succ]
  field_simp [show 0 < (2:ℝ)*m+2 by positivity]

theorem B_le (m : ℕ) : Barnes.B m ≤ 1 := by
  induction m with
  | zero => exact B_zero.le
  | succ m ih =>
    have h : Barnes.B (m+1) < Barnes.B m := by
      apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*m+2 by positivity)
      linarith only [B_step m,B_pos m]
    exact h.le.trans ih

def correction (m : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range m, Barnes.B j * s^(2*j+1)/(2*j+1:ℝ)
def weight (m : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range m, Barnes.B j * s^(2*j)
def loss (m : ℕ) (t : ℝ) := t - correction m (sin t)
def rate (m : ℕ) (t : ℝ) := 1 - cos t * weight m (sin t)

theorem correction_succ (m : ℕ) (s : ℝ) :
    correction (m+1) s = correction m s + Barnes.B m * s^(2*m+1)/(2*m+1:ℝ) :=
  sum_range_succ _ m

theorem loss_deriv (m : ℕ) (x : ℝ) : HasDerivAt (loss m) (rate m x) x := by
  induction m with
  | zero =>
    unfold loss
    simpa [rate,weight,correction] using hasDerivAt_id' x
  | succ m ih =>
    have h := ih.sub ((((Real.hasDerivAt_sin x).pow (2*m+1)).const_mul
      (Barnes.B m)).div_const (2*m+1:ℝ))
    convert h using 1
    · funext t
      simp only [Pi.sub_apply,Pi.pow_apply,loss,correction_succ]
      ring
    · simp only [rate,weight,sum_range_succ,Nat.add_sub_cancel]
      push_cast
      field_simp [show (0:ℝ) < 2*m+1 by positivity]
      ring

theorem rate_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (rate (m+1)) ((2*(m:ℝ)+1)*Barnes.B m * sin x^(2*m+1)) x := by
  induction m with
  | zero =>
    unfold rate
    simpa [weight,B_zero] using (Real.hasDerivAt_cos x).const_sub 1
  | succ m ih =>
    have h := ih.sub ((Real.hasDerivAt_cos x).mul
      (((Real.hasDerivAt_sin x).pow (2*(m+1))).const_mul (Barnes.B (m+1))))
    convert h using 1
    · funext t
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,rate,weight,sum_range_succ]
      ring
    · simp only [Pi.pow_apply]
      rw [show 2*(m+1)-1 = 2*m+1 by omega]
      push_cast
      rw [← mul_assoc,← B_step]
      linear_combination ((2*(m:ℝ)+2)*Barnes.B (m+1)*sin x^(2*m+1)) *
        (Real.sin_sq_add_cos_sq x)

end FieldTarget.CylinderThesis.MemeFrame
