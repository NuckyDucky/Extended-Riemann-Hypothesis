import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace E31.Blend
open Complex Metric
open scoped Real

def h (L : ℂ) := -I*L/2
def b (M : ℕ) (L J : ℂ) := -2*(M:ℂ)*L-2*J
def P (u L : ℂ) := u * exp (h L)
def A (M : ℕ) (u L J : ℂ) := u * exp (b M L J)
def corrected (M : ℕ) (p a : ℂ) := p * exp (-I/(4*(M:ℂ)-I)*log (a/p))
def t (M : ℕ) (J : ℂ) := 2*‖J‖/Real.sqrt (16*(M:ℝ)^2+1)

theorem denom_norm (M : ℕ) :
    ‖4*(M:ℂ)-I‖ = Real.sqrt (16*(M:ℝ)^2+1) := by
  rw [Complex.norm_def,Complex.normSq_apply]
  congr 1
  norm_num
  ring

theorem denom_ne (M : ℕ) : 4*(M:ℂ)-I ≠ 0 := by
  rw [← norm_ne_zero_iff,denom_norm]
  positivity

theorem ratio {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ) :
    A M u L J / P u L = exp (b M L J - h L) := by
  rw [A,P,mul_div_mul_left _ _ hu,exp_sub]

theorem cancel (M : ℕ) (L J : ℂ) :
    h L + -I/(4*(M:ℂ)-I)*(b M L J-h L) = 2*I*J/(4*(M:ℂ)-I) := by
  have hd := denom_ne M
  unfold h b
  field_simp
  ring

theorem exact_blend {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (lo : -π < (b M L J-h L).im) (hi : (b M L J-h L).im ≤ π) :
    corrected M (P u L) (A M u L J) = u * exp (2*I*J/(4*(M:ℂ)-I)) := by
  rw [corrected,ratio hu,Complex.log_exp lo hi,P,mul_assoc,← exp_add,cancel]

theorem exp_error (w : ℂ) : ‖exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have H : ∀ x ∈ closedBall (0:ℂ) ‖w‖, ‖exp x‖ ≤ Real.exp ‖w‖ := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm x).trans hx)
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp)
    (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt) H
    (convex_closedBall _ _) (mem_closedBall_self (norm_nonneg _))
    (show w ∈ closedBall (0:ℂ) ‖w‖ by simp)
  simpa [mul_comm] using e

theorem residual_norm (M : ℕ) (J : ℂ) :
    ‖2*I*J/(4*(M:ℂ)-I)‖ = t M J := by
  rw [norm_div,norm_mul,norm_mul,norm_I,mul_one,denom_norm,t]
  norm_num

theorem relative_error {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (lo : -π < (b M L J-h L).im) (hi : (b M L J-h L).im ≤ π) :
    ‖corrected M (P u L) (A M u L J)/u - 1‖ ≤ t M J * Real.exp (t M J) := by
  rw [exact_blend hu M L J lo hi,mul_div_cancel_left₀ _ hu,← residual_norm]
  exact exp_error _

theorem exact_winding {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ) :
    let k := toIocDiv Real.two_pi_pos (-π) (b M L J-h L).im
    corrected M (P u L) (A M u L J) =
      u * exp ((2*I*J-2*π*(k:ℂ))/(4*(M:ℂ)-I)) := by
  dsimp only
  rw [corrected,ratio hu,Complex.log_exp_eq_sub_toIocDiv,P,mul_assoc,← exp_add,
    mul_sub,← add_sub_assoc,cancel]
  congr 2
  have hd := denom_ne M
  field_simp
  linear_combination ((π:ℂ)*(toIocDiv Real.two_pi_pos (-π) (b M L J-h L).im:ℂ)) * Complex.I_sq

theorem no_wrap (M : ℕ) (L J : ℂ)
    (small : (2*(M:ℝ)+1/2)*‖L‖+2*‖J‖ < π) :
    -π < (b M L J-h L).im ∧ (b M L J-h L).im ≤ π := by
  have H : |(b M L J-h L).im| < π := calc
    _ ≤ ‖b M L J-h L‖ := Complex.abs_im_le_norm _
    _ ≤ ‖b M L J‖ + ‖h L‖ := norm_sub_le _ _
    _ ≤ (‖-2*(M:ℂ)*L‖ + ‖2*J‖) + ‖h L‖ := add_le_add_left (norm_sub_le _ _) _
    _ = (2*(M:ℝ)+1/2)*‖L‖+2*‖J‖ := by
      simp only [h,norm_mul,norm_div,norm_neg,norm_I,Complex.norm_natCast]
      norm_num
      ring
    _ < π := small
  exact ⟨(abs_lt.mp H).1,(abs_lt.mp H).2.le⟩

theorem relative_error_small {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (small : (2*(M:ℝ)+1/2)*‖L‖+2*‖J‖ < π) :
    ‖corrected M (P u L) (A M u L J)/u - 1‖ ≤ t M J * Real.exp (t M J) :=
  relative_error hu M L J (no_wrap M L J small).1 (no_wrap M L J small).2

#print axioms no_wrap
#print axioms relative_error_small
#print axioms denom_norm
#print axioms denom_ne
#print axioms ratio
#print axioms cancel
#print axioms exact_blend
#print axioms exp_error
#print axioms residual_norm
#print axioms relative_error
#print axioms exact_winding
end E31.Blend

