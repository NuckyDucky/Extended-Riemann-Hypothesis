import ResidualSingle

/-! ## Strong converse at seventeen ternary digits per block

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open OrbArithmetic.Cylinders (missed)

def delta : ℝ := 27*log 2 - 17*log 3

theorem delta_pos : 0 < delta := by
  have h : (3:ℝ)^17 < 2^27 := by norm_num
  have e := log_lt_log (by positivity) h
  rw [log_pow,log_pow] at e
  norm_num at e
  exact sub_pos.mpr e

lemma triples (r : ℕ) : missed 3 (81*r) = 27*r := by
  unfold missed
  rw [show 3^(3+1) = (81:ℕ) by norm_num,Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem rate (r n : ℕ) (T ρ : ℝ) :
    ρ * factor n T * (3:ℝ)^(17*r*n) / 2^(missed 3 (81*r)*n) =
      ρ * exp (n * (100*T - r*delta)) := by
  rw [triples,mul_assoc, mul_div_assoc]
  apply congrArg (ρ * ·)
  apply log_injOn_pos (Set.mem_Ioi.mpr (div_pos (mul_pos (factor_pos ..) (by positivity)) (by positivity)))
    (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_div (by exact (mul_pos (factor_pos ..)
      (by positivity)).ne') (by positivity),log_mul (factor_pos ..).ne' (by positivity),
      factor,log_exp,log_pow,log_pow,log_exp,delta]
  push_cast
  ring

theorem strong {α T ρ : ℝ} {r n : ℕ}
    (h : α * (2:ℝ)^(missed 3 (81*r)*n) ≤ ρ * factor n T * 3^(17*r*n)) :
    α ≤ ρ * exp (n * (100*T - r*delta)) := by
  rw [← rate]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem vanish (T ρ : ℝ) (hρ : 0 < ρ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 0 < n → ρ * exp (n * (100*T - r*delta)) < ε := by
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt ((100*T + max 0 (log ρ - log ε))/delta)
  filter_upwards [eventually_ge_atTop r₀] with r hr n hn
  have hi := (div_lt_iff₀ delta_pos).mp (hr₀.trans_le (Nat.cast_le.mpr hr))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← log_lt_log_iff (mul_pos hρ (exp_pos _)) he,log_mul hρ.ne' (exp_pos _).ne',log_exp]
  have a₁ := le_max_left (0:ℝ) (log ρ - log ε)
  have a₂ := le_max_right (0:ℝ) (log ρ - log ε)
  have ha : 100*T - r*delta ≤ 0 := by linarith only [hi,a₁]
  linarith only [hi,a₂,mul_le_mul_of_nonpos_right hn' ha]

#print axioms delta_pos
#print axioms triples
#print axioms rate
#print axioms strong
#print axioms vanish
end OrbArithmetic.Residual
