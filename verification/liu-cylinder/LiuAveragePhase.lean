import LiuParity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
The balanced-sign coefficient and adjacent phase follow lean/SuperZeta/Barnes.lean
and lean/SuperZeta/FactorialPhase.lean. We use the real, unwrapped phase.
All division by a phase height requires that height to be nonzero.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Finset LiuParity

def balanced (n : ℕ) : ℝ := n.centralBinom / 4^n
def barnes (n : ℕ) : ℝ := π * n * balanced n ^ 2
def dottieHeight : ℝ :=
  2 * π / (160 * log (1 + (0.00000004749479070945369 / 0.509892982511772)^2))

def angle (H : ℝ) (n : ℕ) : ℝ := H/2 * log (1 + 1/(4*(n:ℝ)*(n+1)))

theorem dottie_pos : 0 < dottieHeight := by
  have h : (1 : ℝ) < 1 + (0.00000004749479070945369 / 0.509892982511772)^2 :=
    by norm_num
  exact div_pos (by positivity) (mul_pos (by norm_num) (log_pos h))

theorem even_Q (n : ℕ) : Q (2*n) = n.centralBinom := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega, ← Nat.centralBinom_eq_two_mul_choose, mul_assoc] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n))
  simpa only [show 2*n/2=n by omega, h] using qmul (2*n)

theorem track_even (n : ℕ) :
    track (fun d => ArithmeticFunction.vonMangoldt d) (2*n) =
      log (balanced n) + (n:ℝ) * log 4 := by
  have hp : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  rw [liu_eq, ← qlog, even_Q, balanced, log_div hp.ne' (by positivity),
    log_pow, sub_add_cancel]

theorem balanced_pos (n : ℕ) : 0 < balanced n :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem balanced_succ (n : ℕ) :
    balanced (n+1) = balanced n * ((2*n+1)/(2*n+2)) := by
  have h : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
      2*(2*(n:ℝ)+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold balanced
  rw [pow_succ]
  field_simp
  linear_combination 2*h

theorem barnes_pos {n : ℕ} (hn : 0 < n) : 0 < barnes n := by
  have := balanced_pos n
  unfold barnes
  positivity

theorem angle_log (H : ℝ) {n : ℕ} (hn : 0 < n) :
    angle H n = H/2 * (log (barnes (n+1)) - log (barnes n)) := by
  rw [angle, ← log_div (barnes_pos (Nat.succ_pos n)).ne' (barnes_pos hn).ne']
  congr 2
  have h := balanced_pos n
  rw [barnes, barnes, balanced_succ, Nat.cast_succ]
  field_simp
  ring

theorem phase_sum (H : ℝ) (n : ℕ) :
    (∑ j ∈ range n, angle H (j+1)) =
      H/2 * (log (barnes (n+1)) - log (barnes 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, angle_log H (Nat.succ_pos _)]
    ring

/-- Decode the integer before taking any finite-place reading. -/
def decode (H : ℝ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    ⌊4^(n+1) * sqrt (barnes 1 * exp (2 * (∑ j ∈ range n, angle H (j+1)) / H) /
      (π * ((n:ℝ)+1)))⌋₊

theorem decode_eq {H : ℝ} (hH : H ≠ 0) (n : ℕ) : decode H n = n.centralBinom := by
  cases n with
  | zero => simp [decode]
  | succ n =>
    have h1 := barnes_pos (show 0 < 1 by decide)
    have hn := barnes_pos (Nat.succ_pos n)
    have h : barnes (n+1) / (π * ((n:ℝ)+1)) = balanced (n+1)^2 := by
      rw [barnes, Nat.cast_succ]
      exact mul_div_cancel_left₀ _ (by positivity)
    rw [decode, phase_sum, show 2 * (H/2 * (log (barnes (n+1)) - log (barnes 1))) / H =
      log (barnes (n+1)) - log (barnes 1) by field_simp,
      Real.exp_sub, Real.exp_log hn, Real.exp_log h1, mul_div_cancel₀ _ h1.ne',
      h, Real.sqrt_sq (balanced_pos _).le, balanced, mul_div_cancel₀ _ (by positivity),
      Nat.floor_natCast]

theorem factorial_small (p : Nat.Primes) {n : ℕ} (h : n < p.val^2) :
    n.factorial.factorization p.val = n/p.val := by
  rw [Nat.factorization_factorial p.property (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) h)]
  simp

def carry (p n : ℕ) : ℝ := (((2*n / p) % 2 : ℕ) : ℝ)

/-- No higher carry is present below p². -/
theorem carry_eq (p : Nat.Primes) (n : ℕ) (h : 2*n < p.val^2) :
    ((n.centralBinom.factorization p.val : ℕ) : ℝ) = carry p.val n := by
  have he := congrArg (fun m : ℕ => m.factorization p.val) (qmul (2*n))
  rw [Nat.factorization_mul (qpos _).ne'
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne',
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at he
  simp only [show 2*n/2=n by omega,
    Finsupp.add_apply, factorial_small p h, factorial_small p (show n < p.val^2 by omega),
    even_Q] at he
  unfold carry
  exact_mod_cast (show n.centralBinom.factorization p.val = (2*n/p.val)%2 by
    rw [← parity_bit,show 2*n/2=n by omega]
    omega)

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.track_even
#print axioms FieldTarget.LiuAverage.decode_eq
#print axioms FieldTarget.LiuAverage.carry_eq
