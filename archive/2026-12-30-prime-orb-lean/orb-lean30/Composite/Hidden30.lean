import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

noncomputable section
namespace OrbHidden30
open Complex Filter Topology
open scoped Real
/-- At index n the maps are used to move from level n to n+1. -/
def L : ℂ := π / 2 * I
def principal (n : ℕ) : ℂ := (-1)^n * L
def retained (n : ℕ) : ℂ := (2*n+1 : ℂ)*L
def tower (f : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => z
  | n+1 => exp (f n * tower f z n)

theorem diff (n : ℕ) :
    retained n - principal n = (↑((n+1)/2 : ℕ) : ℂ) * (2 * π * I) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [show (k+k+1)/2=k by omega]
    unfold principal retained L
    rw [← two_mul k, pow_mul]
    push_cast
    norm_num
    ring
  · rw [show (2*k+1+1)/2=k+1 by omega]
    unfold principal retained L
    rw [pow_succ, pow_mul]
    push_cast
    norm_num
    ring

theorem ratio (n : ℕ) (x : ℂ) :
    exp (retained n*x) / exp (principal n*x) =
      exp ((↑((n+1)/2 : ℕ) : ℂ) * (2 * π * I)*x) := by
  rw [← exp_sub, ← sub_mul, diff]

theorem bases (n : ℕ) :
    exp (retained n) = I^(2*n+1) ∧ exp (principal n) = I^(2*n+1) := by
  have he : exp (retained n) = I^(2*n+1) := by
    rw [retained, ← show exp L = I from exp_pi_div_two_mul_I, ← exp_natCast_mul]
    push_cast
    rfl
  refine ⟨he, ?_⟩
  have h := congrArg exp (diff n)
  rw [exp_sub, exp_nat_mul_two_pi_mul_I, div_eq_one_iff_eq (exp_ne_zero _)] at h
  exact h.symm.trans he

theorem seed : tower principal 1 1 = I ∧ tower retained 1 1 = I ∧
    tower retained 1 2 / tower principal 1 2 = exp (-2 * π) := by
  have hp : tower principal 1 1 = I := by simpa [tower] using (bases 0).2
  have hr : tower retained 1 1 = I := by simpa [tower] using (bases 0).1
  refine ⟨hp,hr,?_⟩
  change exp (retained 1 * tower retained 1 1) / exp (principal 1 * tower principal 1 1) = _
  rw [hr,hp,ratio]
  congr 1
  norm_num
  rw [mul_assoc, I_mul_I]
  ring

theorem no_limit (z p : ℂ) : ¬ Tendsto (tower principal z) atTop (𝓝 p) := by
  intro h
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have ha := (tendsto_add_atTop_nat 1).comp hd
  have hb := (tendsto_add_atTop_nat 1).comp ha
  have h₁ : p = exp (L*p) := by
    apply tendsto_nhds_unique (h.comp ha)
    simpa [Function.comp_def,tower,principal,pow_mul] using
      (continuous_exp.tendsto (L*p)).comp ((h.comp hd).const_mul L)
  have h₂ : p = exp (-L*p) := by
    apply tendsto_nhds_unique (h.comp hb)
    simpa [Function.comp_def,tower,principal,pow_succ,pow_mul] using
      (continuous_exp.tendsto (-L*p)).comp ((h.comp ha).const_mul (-L))
  have hsq : p^2 = 1 := by
    calc
      p^2 = exp (L*p) * exp (-L*p) := by rw [← h₁, ← h₂, sq]
      _ = 1 := by rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  rcases sq_eq_one_iff.mp hsq with rfl|rfl
  · rw [mul_one, L, exp_pi_div_two_mul_I] at h₁
    simpa using congrArg Complex.re h₁
  · rw [mul_neg_one, L, ← neg_mul, ← neg_div, exp_neg_pi_div_two_mul_I] at h₁
    simpa using congrArg Complex.re h₁

/-- §107. Two updates decouple for all complex parameters. -/
def pair (a : ℂ) (u : ℂ × ℂ) := (exp (a*u.2), exp (-a*u.1))
def g (a z : ℂ) := exp (a*exp (-a*z))
theorem decouple (a x y : ℂ) : pair a (pair a (x,y)) = (g a x, g (-a) y) := by
  simp [pair,g]

/-- §108. Exact derivative before taking norms, for both choices of logs. -/
theorem derivative (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    HasDerivAt (fun x => tower f x n)
      (∏ j ∈ Finset.range n, f j * tower f z (j+1)) z := by
  induction n with
  | zero => simpa [tower] using hasDerivAt_id' z
  | succ n ih =>
    rw [Finset.prod_range_succ]
    simp only [tower]
    convert (ih.const_mul (f n)).cexp using 1
    simp only [tower]
    ring

theorem distortion (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    ‖deriv (fun x => tower f x n) z‖ =
      ∏ j ∈ Finset.range n, ‖f j‖ * ‖tower f z (j+1)‖ := by
  rw [(derivative f z n).deriv, norm_prod]
  simp only [norm_mul]

def angle (n : ℕ) : ℝ := (2*n+1 : ℝ)*π/2

theorem retained_eq (n : ℕ) : retained n = (angle n : ℂ) * I := by
  unfold retained L angle
  push_cast
  ring

theorem norm_retained (n : ℕ) : ‖retained n‖ = angle n := by
  have hn : 0 < angle n := by unfold angle; positivity
  rw [retained_eq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]

theorem digits (n : ℕ) (x : ℂ) :
    Real.log ‖exp (retained n*x)‖ / Real.log 10 = -angle n * x.im / Real.log 10 := by
  rw [norm_exp,Real.log_exp,retained_eq]
  simp [mul_re,mul_im]

theorem polar (n : ℕ) (x : ℂ) (q : ℤ) :
    let φ := angle n*x.re - q*(2*π)
    exp (retained n*x) =
      (Real.exp (-angle n*x.im) : ℂ) * (Real.cos φ + (Real.sin φ : ℂ)*I) := by
  dsimp only
  rw [← exp_ofReal_mul_I, ofReal_sub, sub_mul, ofReal_mul, ofReal_mul, ofReal_intCast,
    mul_assoc (q : ℂ), ofReal_mul, ofReal_ofNat, exp_sub, exp_int_mul_two_pi_mul_I,
    div_one, ofReal_exp, ← exp_add, retained_eq]
  congr 1
  push_cast
  apply Complex.ext <;> simp [mul_re, mul_im]

theorem decimal (t : ℝ) : (10 : ℝ) ^ (t / Real.log 10) = Real.exp t := by
  have h : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10),mul_div_cancel₀ _ h.ne']

theorem step (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    deriv (fun x => tower f x (n+1)) z =
      f n * tower f z (n+1) * deriv (fun x => tower f x n) z := by
  rw [(derivative f z (n+1)).deriv, (derivative f z n).deriv, Finset.prod_range_succ, mul_comm]

/-- Proposition 108.1 at level n+1, for any reduction by q turns. -/
theorem retained_step (n : ℕ) (z : ℂ) (q : ℤ) :
    let x := tower retained z n
    let y := tower retained z (n+1)
    let d := Real.log ‖y‖ / Real.log 10
    let φ := angle n*x.re - q*(2*π)
    d = -angle n*x.im / Real.log 10 ∧
    y = (((10 : ℝ)^d : ℝ) : ℂ) * (Real.cos φ + (Real.sin φ : ℂ)*I) ∧
    deriv (fun w => tower retained w (n+1)) z =
      I * (angle n : ℂ) * y * deriv (fun w => tower retained w n) z ∧
    ‖deriv (fun w => tower retained w (n+1)) z‖ =
      ∏ j ∈ Finset.range (n+1), angle j * ‖tower retained z (j+1)‖ := by
  dsimp only
  have hd : Real.log ‖tower retained z (n+1)‖ / Real.log 10 =
      -angle n*(tower retained z n).im / Real.log 10 := digits n _
  refine ⟨hd,?_,?_,?_⟩
  · rw [hd,decimal]
    exact polar n _ q
  · rw [step,retained_eq,mul_comm I]
  · rw [distortion]
    simp only [norm_retained]

#print axioms retained_step
#print axioms decimal
#print axioms step
#print axioms retained_eq
#print axioms norm_retained
#print axioms digits
#print axioms polar
#print axioms decouple
#print axioms derivative
#print axioms distortion
#print axioms diff
#print axioms ratio
#print axioms bases
#print axioms seed
#print axioms no_limit
end OrbHidden30






