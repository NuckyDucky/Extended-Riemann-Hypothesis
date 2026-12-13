import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict endpoints via the two roots of a quadratic

We use the polynomial approximation from Mathlib's analytic part of
Lindemann-Weierstrass. Adding the two errors removes the odd powers.
The resulting integer is divisible by a large prime on just one side
of the equation. This rules out the packing endpoint even at a single
integer base. There is no zeta or field hypothesis in this file.
-/
namespace FieldTarget.OrbitLog
open Polynomial Filter
open scoped Nat

theorem trace_integer {z : ℂ} {m : ℕ} (hz : z^2 = m) (g : ℤ[X]) :
    ∃ a : ℤ, aeval z g + aeval (-z) g = (a:ℂ) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,by rw [map_add,map_add,Int.cast_add,← ha,← hb]; ring⟩
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_mul,map_pow,map_pow,aeval_X,aeval_X,
      aeval_C,aeval_C]
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · refine ⟨2*a*(m:ℤ)^k,?_⟩
      rw [hk,← two_mul,pow_mul,pow_mul,neg_sq,hz]
      change (a:ℂ) * (m:ℂ)^k + (a:ℂ) * (m:ℂ)^k = _
      push_cast
      ring
    · refine ⟨0,?_⟩
      rw [hk,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq,Int.cast_zero]
      ring

/-- A positive integer cannot be an integral multiple of this two-root trace. -/
theorem no_integer_trace {z : ℂ} {m : ℕ} (hz : z^2 = m) (hm : 0 < m)
    (l a : ℕ) (ha : 0 < a) :
    (l:ℂ) * (Complex.exp z + Complex.exp (-z)) ≠ a := by
  intro h
  let f : ℤ[X] := X^2 - C (m:ℤ)
  have hf : f.eval 0 ≠ 0 := by simp [f,hm.ne']
  have hn : f ≠ 0 := fun e => hf (by rw [e,eval_zero])
  have roots (x : ℂ) (hx : x^2 = m) : x ∈ f.aroots ℂ := by
    exact mem_aroots.mpr ⟨hn,by simp [f,hx]⟩
  obtain ⟨c,approx⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (2*(l:ℝ)) c 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0:ℝ)<1))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (N + (f.eval 0).natAbs + a + 1)
  obtain ⟨n,hnd,g,_,happrox⟩ := approx p (by omega) hprime
  obtain ⟨s,hs⟩ := trace_integer hz g
  let k : ℤ := n*a - p*(l:ℤ)*s
  have hk : k ≠ 0 := by
    intro hk
    have dvd : (p : ℤ) ∣ n*a := ⟨(l:ℤ)*s,by rw [← mul_assoc]; exact sub_eq_zero.mp hk⟩
    rcases (Nat.prime_iff_prime_int.mp hprime).dvd_or_dvd dvd with h' | h'
    · exact hnd h'
    · have hd : p ∣ a := by exact_mod_cast h'
      exact (Nat.not_dvd_of_pos_of_lt ha (by omega)) hd
  let err (x : ℂ) := n • Complex.exp x - p • aeval x g
  have eq : (k:ℂ) = (l:ℂ) * (err z + err (-z)) := by
    simp only [k,err,zsmul_eq_mul,nsmul_eq_mul]
    push_cast
    rw [← h,← hs]
    ring
  have hx : 1 ≤ ‖(k:ℂ)‖ := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  apply hx.not_gt
  rw [eq,norm_mul,Complex.norm_natCast]
  have e : ‖err z‖ ≤ c^p / (p-1)! := happrox (roots _ hz)
  have e' : ‖err (-z)‖ ≤ c^p / (p-1)! := happrox (roots _ (by rw [neg_sq,hz]))
  calc
    _ ≤ (l:ℝ) * (c^p / (p-1)! + c^p / (p-1)!) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e e')) (by positivity)
    _ = 2 * (l:ℝ) * c^p / (p-1)! := by ring
    _ < 1 := hN p (by omega)

theorem no_square {b D n : ℕ} (hb : 2 ≤ b) (hD : 0 < D) :
    (D:ℝ) * (Real.log b)^2 ≠ n := by
  intro h
  have hlog : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b from hb))
  have hn : 0 < n := by
    have h' : (0:ℝ) < n := h ▸ (show (0:ℝ) < (D:ℝ) * (Real.log b)^2 by positivity)
    exact_mod_cast h'
  let z : ℂ := ((D:ℝ)*Real.log b : ℝ)
  have hz : z^2 = ((D*n:ℕ):ℂ) := by
    have h' : ((D:ℝ)*Real.log b)^2 = ((D*n:ℕ):ℝ) := by
      rw [Nat.cast_mul,← h]; ring
    unfold z
    rw [← Complex.ofReal_pow,h',Complex.ofReal_natCast]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : Complex.exp z = ((b^D:ℕ):ℂ) := by
    unfold z
    rw [← Complex.ofReal_exp,Real.exp_nat_mul,Real.exp_log hb']
    simp
  have hnz : ((b^D:ℕ):ℂ) ≠ 0 := he ▸ Complex.exp_ne_zero z
  apply no_integer_trace hz (Nat.mul_pos hD hn) (b^D) ((b^D)^2+1) (by omega)
  rw [Complex.exp_neg,he,mul_add,mul_inv_cancel₀ hnz]
  push_cast
  ring

/-- In particular no rational proportionality can produce an integral
count by squaring a nontrivial integer log scale. -/
theorem irrational_log_sq {b : ℕ} (hb : 2 ≤ b) : Irrational ((Real.log b)^2) := by
  apply (irrational_iff_ne_rational _).mpr
  intro a D hD h
  have he := (eq_div_iff (by exact_mod_cast hD : (D:ℝ) ≠ 0)).mp h
  have habs := congrArg (fun x : ℝ => |x|) he
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at habs
  apply no_square (n := a.natAbs) hb (Int.natAbs_pos.mpr hD)
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, mul_comm]
  exact habs

end FieldTarget.OrbitLog

#print axioms FieldTarget.OrbitLog.trace_integer
#print axioms FieldTarget.OrbitLog.no_integer_trace
#print axioms FieldTarget.OrbitLog.no_square
#print axioms FieldTarget.OrbitLog.irrational_log_sq
