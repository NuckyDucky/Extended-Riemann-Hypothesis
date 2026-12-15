import Classes
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Synchronous quaternion painting of reciprocal cycles. -/
noncomputable section
open SuperZeta.Reciprocal
namespace Dottie.Paint
open Complex

def u (L P Q : ℂ) := (L*Q - (-L*P)) / (2*I)
def v (L P Q : ℂ) := (L*Q + (-L*P)) / 2
def color (x y : ℂ) : Quaternion ℝ := ⟨x.re,x.im,y.re,-y.im⟩
def axis (h : Quaternion ℝ) := h * (⟨0,1,0,0⟩ : Quaternion ℝ) * star h

theorem axis_coords (x y : ℂ) :
    axis (color x y) = (⟨0, normSq x - normSq y, 2*(x*star y).im,
      -2*(x*star y).re⟩ : Quaternion ℝ) := by
  ext <;> simp [axis, color, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem radial (x y : ℂ) :
    Quaternion.normSq (color x y) + (axis (color x y)).imI = 2*normSq x := by
  rw [axis_coords,Quaternion.normSq_def']
  simp [color,Complex.normSq_apply]
  ring

/-- Any cut gives exactly the same trace, even when factors do not commute. -/
theorem cyclic (a b : List (Quaternion ℝ)) :
    (a ++ b).prod.re = (b ++ a).prod.re := by
  rw [List.prod_append,List.prod_append,Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem channels (L P Q : ℂ) :
    v L P Q + u L P Q*I = L*Q ∧ v L P Q - u L P Q*I = -L*P := by
  unfold u v
  constructor <;> field_simp <;> ring

theorem factor (L P Q : ℂ) :
    u L P Q ^ 2 + v L P Q ^ 2 = -L^2*P*Q := by
  obtain ⟨h,k⟩ := channels L P Q
  calc
    _ = (v L P Q + u L P Q*I)*(v L P Q - u L P Q*I) := by
      linear_combination (u L P Q)^2 * Complex.I_sq
    _ = _ := by rw [h,k]; ring

theorem balance (L P Q : ℂ) :
    2 * exp (v L P Q) * (v L P Q * cos (u L P Q) - u L P Q * sin (u L P Q)) =
      L * (Q * (step L (P,Q)).1 - P * (step L (P,Q)).2) := by
  obtain ⟨h,k⟩ := channels L P Q
  let x := u L P Q
  let y := v L P Q
  calc
    _ = (y + x*I)*exp (y+x*I) + (y-x*I)*exp (y-x*I) := by
      change 2 * exp y * (y * cos x - x * sin x) = _
      rw [sub_eq_add_neg y (x*I), exp_add, exp_add]
      unfold Complex.cos Complex.sin
      simp only [neg_mul]
      ring
    _ = _ := by dsimp [x,y]; rw [h,k]; dsimp [step]; ring

/-- At every phase the cosine determinant splits into a multiplier term
and a term measuring the change of the ordered complex pair. -/
theorem determinant (L P Q : ℂ) :
    let x := u L P Q
    let y := v L P Q
    2 * exp y * (cos x ^ 2 - x ^ 2) =
      2 * exp y * (1 + L^2 * P * Q) * cos x ^ 2 +
      L * (Q * (step L (P,Q)).1 - P * (step L (P,Q)).2) * (y*cos x+x*sin x) := by
  dsimp only
  rw [← balance, show 1+L^2*P*Q = 1-(u L P Q ^ 2 + v L P Q ^ 2) by rw [factor]; ring]
  linear_combination 2 * exp (v L P Q) * (u L P Q)^2 * Complex.sin_sq_add_cos_sq (u L P Q)

theorem parabolic (L P Q : ℂ) (fix : step L (P,Q) = (P,Q))
    (unit : deriv (scalarReturn L) P = 1) :
    cos (u L P Q)^2 - u L P Q^2 = 0 := by
  have h := (fixed_return_multiplier fix).2.symm.trans unit
  change (L*Q)*(-L*P) = 1 at h
  have hz : 1 + L^2*P*Q = 0 := by linear_combination -h
  have e := determinant L P Q
  dsimp only at e
  rw [fix,hz] at e
  simp [mul_comm Q P] at e
  exact e
open Function

theorem rotate_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ} {n : ℕ}
    (hx : IsPeriodicPt f n x) (i : ℕ) : deriv (f^[n]) (f^[i] x) = deriv (f^[n]) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply,ih hx.apply]
    cases n with
    | zero => simp
    | succ k =>
      have e : f^[k] (f x) = x := hx
      calc
        _ = deriv (f ∘ f^[k]) (f x) := by rw [iterate_succ']
        _ = deriv (f^[k] ∘ f) x := by
          rw [deriv_comp _ (hf _) (hf.iterate k _),deriv_comp _ (hf.iterate k _) (hf _),e,mul_comm]
        _ = _ := by rw [iterate_succ]

/-- The derivatives of the two coordinates after one complete paired lap
do not depend on the independently chosen starting phases. -/
theorem same_gains {L : ℂ} {z : ℂ × ℂ} {p q : ℕ} (h : Clocks L z p q) (i j : ℕ) :
    let n := Nat.lcm p q
    let w := phases L z i j
    deriv ((scalarReturn L)^[n]) w.1 = deriv ((scalarReturn L)^[n]) z.1 ∧
    deriv ((scalarReturn (-L))^[n]) w.2 = deriv ((scalarReturn (-L))^[n]) z.2 := by
  have df : ∀ K : ℂ, Differentiable ℂ (scalarReturn K) :=
    fun K w => (scalar_hasDerivAt K w).differentiableAt
  have a : IsPeriodicPt (scalarReturn L) (Nat.lcm p q) z.1 := by
    rw [isPeriodicPt_iff_minimalPeriod_dvd,h.1]
    exact Nat.dvd_lcm_left _ _
  have b : IsPeriodicPt (scalarReturn (-L)) (Nat.lcm p q) z.2 := by
    rw [isPeriodicPt_iff_minimalPeriod_dvd,h.2]
    exact Nat.dvd_lcm_right _ _
  exact ⟨rotate_deriv (df L) a i,rotate_deriv (df (-L)) b j⟩
def B (L x : ℂ) := exp (-L*x)

theorem intermediate (L : ℂ) :
    Semiconj (B L) (scalarReturn L) (scalarReturn (-L)) := by
  intro x
  simp [B, scalarReturn]

/-- Offset k gives a paired cycle of the very same odd period. -/
theorem odd_lift {L x : ℂ} {k : ℕ} (h : minimalPeriod (scalarReturn L) x = 2*k+1) :
    minimalPeriod (step L) (x,B L ((scalarReturn L)^[k] x)) = 2*k+1 := by
  have hret : (scalarReturn L)^[2*k+1] x = x := h ▸ iterate_minimalPeriod
  apply first_period (by omega)
  · rw [iterate_succ_apply',paired_even]
    dsimp only [phases,step]
    rw [← (intermediate L).iterate_right k _]
    rw [iterate_succ_apply',two_mul,iterate_add_apply] at hret
    exact Prod.ext hret rfl
  · intro i hi hil e
    have he : (step L)^[2*i] (x,B L ((scalarReturn L)^[k] x)) =
        (x,B L ((scalarReturn L)^[k] x)) := by rw [two_mul,iterate_add_apply,e,e]
    rw [paired_even] at he
    have hs : IsPeriodicPt (scalarReturn L) i x := congrArg Prod.fst he
    have := hs.minimalPeriod_le hi
    omega

theorem intermediate_gain {L x : ℂ} {n : ℕ} (h : IsPeriodicPt (scalarReturn L) n x) :
    deriv ((scalarReturn (-L))^[n]) (B L x) = deriv ((scalarReturn L)^[n]) x := by
  by_cases hL : L = 0
  · subst L
    cases n with
    | zero => simp
    | succ n =>
      have : x = 1 := by
        change (scalarReturn 0)^[n+1] x = x at h
        rw [iterate_succ_apply'] at h
        simpa [scalarReturn] using h.symm
      simp [this,B]
  have df : ∀ K : ℂ, Differentiable ℂ (scalarReturn K) :=
    fun K w => (scalar_hasDerivAt K w).differentiableAt
  have db : ∀ z, HasDerivAt (B L) (-L * B L z) z := by
    intro z
    unfold B
    simpa [mul_comm] using (((hasDerivAt_id z).const_mul (-L)).cexp)
  have eq : B L ∘ (scalarReturn L)^[n] = (scalarReturn (-L))^[n] ∘ B L :=
    funext ((intermediate L).iterate_right n)
  have g := congrArg (fun f : ℂ → ℂ => deriv f x) eq
  rw [deriv_comp _ (db _).differentiableAt ((df L).iterate n _),
      deriv_comp _ ((df (-L)).iterate n _) (db _).differentiableAt,
      show (scalarReturn L)^[n] x = x from h,(db x).deriv,mul_comm (-L * B L x)] at g
  exact mul_right_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hL) (Complex.exp_ne_zero _)) g.symm
end Dottie.Paint
