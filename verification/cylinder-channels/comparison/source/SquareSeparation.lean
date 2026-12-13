import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square cuts in different periods

The ratio between the period factors costs at most `b^2`. Clearing the
smaller period gives two positive integers, distinguished by valuation
parity at the prime on the side carrying the extra power of `q`.
-/
namespace FieldTarget.SquareSeparation
open Real

/-- A lower Lipschitz bound on `(0,U]`, retaining the full separation of the inputs. -/
theorem log_span {U x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ U) (hyu : y ≤ U) :
    |x - y| / U ≤ |log x - log y| := by
  have step {s t : ℝ} (ht : 0 < t) (hst : t ≤ s) (hsu : s ≤ U) :
      |s - t| / U ≤ |log s - log t| := by
    have hs := ht.trans_le hst
    have h := log_le_sub_one_of_pos (div_pos ht hs)
    rw [log_div ht.ne' hs.ne'] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hst) hs hsu).trans ?_
    rw [sub_div, div_self hs.ne']
    refine le_trans ?_ (le_abs_self _)
    linarith only [h]
  rcases le_total y x with h | h
  · exact step hy h hxu
  · rw [abs_sub_comm x y, abs_sub_comm (log x) (log y)]
    exact step hx h hyu

theorem integer_gap {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  have hp' : (0 : ℝ) < p := by positivity
  have sep : (1 : ℝ) ≤ |(p : ℝ) - q| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      exact le_sub_iff_add_le'.mpr (by exact_mod_cast h)
    · refine le_trans ?_ (le_abs_self _)
      exact le_sub_iff_add_le'.mpr (by exact_mod_cast h)
  exact (div_le_div_of_nonneg_right sep (hp'.le.trans hpu)).trans
    (log_span hp' (by positivity) hpu hqu)

theorem distinct {q a d : ℕ} {p r : Nat.Primes} (n : ℕ) (hq : 0 < q)
    (hp : q < p.val) (ha : 0 < a) (hd : 0 < d) (hne : p ≠ r) :
    p.val * d^2 * q^n ≠ r.val * a^2 := by
  intro he
  have hpr : p.val ≠ r.val := fun h => hne (Nat.Primes.coe_nat_injective h)
  have h := congrArg (fun m : ℕ => m.factorization p.val) he
  rw [Nat.factorization_mul (Nat.mul_pos p.property.pos (pow_pos hd 2)).ne'
      (pow_pos hq n).ne',
    Nat.factorization_mul p.property.ne_zero (pow_pos hd 2).ne',
    Nat.factorization_mul r.property.ne_zero (pow_pos ha 2).ne',
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    p.property.factorization, r.property.factorization] at h
  simp [hpr, Nat.factorization_eq_zero_of_lt hp] at h
  omega

private theorem ordered {q : ℕ} {b U A c : ℝ} {p r : Nat.Primes} {a d : ℕ} {k l : ℤ}
    (hq : 2 ≤ q) (hb : 1 ≤ b) (hU : 0 < U) (hA : 0 < A)
    (hp : q < p.val) (hpU : (p.val : ℝ) ≤ U) (hrU : (r.val : ℝ) ≤ U)
    (ha : 0 < a) (hd : 0 < d) (haA : (a : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A)
    (hk : -log b ≤ (k : ℝ) * log q) (hl : (l : ℝ) * log q ≤ log b)
    (hne : p ≠ r) (hkl : k ≤ l) :
    1 / (U * A^2 * b^2) ≤
      |(log p.val - (2 * (log a - log c) + k * log q)) -
       (log r.val - (2 * (log d - log c) + l * log q))| := by
  let n := (l - k).toNat
  have hn : (n : ℤ) = l - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
  have hn' := congrArg (fun z : ℤ => (z : ℝ)) hn
  push_cast at hn'
  have hq0 : 0 < q := by omega
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hpow : (q : ℝ)^n ≤ b^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, hn']
    push_cast
    linarith only [hk, hl]
  have hleft : ((p.val * d^2 * q^n : ℕ) : ℝ) ≤ U * A^2 * b^2 := by
    push_cast
    exact mul_le_mul (mul_le_mul hpU (pow_le_pow_left₀ (by positivity) hdA 2)
      (sq_nonneg _) hU.le) hpow (by positivity) (mul_pos hU (pow_pos hA 2)).le
  have hright : ((r.val * a^2 : ℕ) : ℝ) ≤ U * A^2 * b^2 := by
    push_cast
    exact (mul_le_mul hrU (pow_le_pow_left₀ (by positivity) haA 2)
      (sq_nonneg _) hU.le).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
  have hp0 := p.property.pos
  have hr0 := r.property.pos
  have h := integer_gap (Nat.mul_pos (Nat.mul_pos hp0 (pow_pos hd 2)) (pow_pos hq0 n))
    (Nat.mul_pos hr0 (pow_pos ha 2)) hleft hright (distinct n hq0 hp ha hd hne)
  push_cast at h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, hn'] at h
  push_cast at h
  refine h.trans_eq (congrArg abs ?_)
  ring

/-- Uniform separation for different labels, including distinct window periods. -/
theorem separated {q : ℕ} {b U A c : ℝ} {p r : Nat.Primes} {a d : ℕ} {k l : ℤ}
    (hq : 2 ≤ q) (hb : 1 ≤ b) (hU : 0 < U) (hA : 0 < A) (_hc : 0 < c)
    (hp : q < p.val) (hr : q < r.val) (hpU : (p.val : ℝ) ≤ U) (hrU : (r.val : ℝ) ≤ U)
    (ha : 0 < a) (hd : 0 < d) (haA : (a : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A)
    (hk : |(k : ℝ) * log q| ≤ log b) (hl : |(l : ℝ) * log q| ≤ log b)
    (hne : p ≠ r) :
    1 / (U * A^2 * b^2) ≤
      |(log p.val - (2 * (log a - log c) + k * log q)) -
       (log r.val - (2 * (log d - log c) + l * log q))| := by
  rcases le_total k l with hkl | hlk
  · exact ordered hq hb hU hA hp hpU hrU ha hd haA hdA
      (abs_le.mp hk).1 (abs_le.mp hl).2 hne hkl
  · rw [abs_sub_comm]
    exact ordered hq hb hU hA hr hrU hpU hd ha hdA haA
      (abs_le.mp hl).1 (abs_le.mp hk).2 hne.symm hlk

end FieldTarget.SquareSeparation

#print axioms FieldTarget.SquareSeparation.log_span
#print axioms FieldTarget.SquareSeparation.integer_gap
#print axioms FieldTarget.SquareSeparation.distinct
#print axioms FieldTarget.SquareSeparation.separated
