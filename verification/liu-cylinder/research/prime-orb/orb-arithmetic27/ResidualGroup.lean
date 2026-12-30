import ResidualRate

/-! ## The exact deficit for jointly coded groups of blocks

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

variable {H M r : ℕ} {T₀ α : ℝ}

theorem deficit (hm : 0 < M) (gap : M < H) :
    0 < log H - log M :=
  sub_pos.mpr (log_lt_log (by positivity) (by exact_mod_cast gap))

theorem exponent (hh : 0 < H) (hm : 0 < M)
    (h : α * (H:ℝ)^(r*n) ≤ 2 * factor n T₀ * (M:ℝ)^(r*n)) :
    α ≤ 2 * exp (n * (100*T₀ - r*(log H-log M))) := by
  have eq : 2 * exp (n * (100*T₀ - r*(log H-log M))) =
      2 * factor n T₀ * (M:ℝ)^(r*n) / (H:ℝ)^(r*n) := by
    rw [mul_assoc (2:ℝ) (factor n T₀),mul_div_assoc]
    apply congrArg ((2:ℝ) * ·)
    apply log_injOn_pos (Set.mem_Ioi.mpr (exp_pos _))
      (Set.mem_Ioi.mpr (div_pos (mul_pos (factor_pos ..) (by positivity)) (by positivity)))
    rw [log_div (mul_pos (factor_pos ..) (by positivity)).ne' (by positivity),
      log_mul (factor_pos ..).ne' (by positivity),factor,log_exp,log_pow,log_pow,log_exp]
    push_cast
    ring
  rw [eq]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem cutoff (hm : 0 < M) (gap : M < H) (T₀ : ℝ) (hα : 0 < α) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 0 < n →
      2 * factor n T₀ * (M:ℝ)^(r*n) < α * (H:ℝ)^(r*n) := by
  have pos := deficit hm gap
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt ((100*T₀ + max 0 (log 2 - log α))/(log H - log M))
  filter_upwards [eventually_ge_atTop r₀] with r hr n hn
  by_contra! he
  have e := exponent (hm.trans gap) hm he
  have hi := (div_lt_iff₀ pos).mp (hr₀.trans_le (Nat.cast_le.mpr hr))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_le_log hα e
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
  have a₁ := le_max_left (0:ℝ) (log 2 - log α)
  have a₂ := le_max_right (0:ℝ) (log 2 - log α)
  have ha : 100*T₀ - r*(log H-log M) ≤ 0 := by linarith only [hi,a₁]
  linarith only [hi,a₂,hl,mul_le_mul_of_nonpos_right hn' ha]

def groupSize (b : ℕ) := 2^(27*b)

theorem grouped (b r n : ℕ) :
    2^(Cylinders.missed 3 (81*(b*r))*n) = (groupSize b)^(r*n) := by
  rw [triples,groupSize,← pow_mul]
  congr 1
  ring

theorem grouped_real (b r n : ℕ) :
    (2:ℝ)^(Cylinders.missed 3 (81*(b*r))*n) = (groupSize b:ℝ)^(r*n) := by
  exact_mod_cast grouped b r n

theorem packet :
    3^17 < groupSize 1 ∧ groupSize 1 ≤ 3^18 ∧
    3^476 < groupSize 28 ∧ groupSize 28 ≤ 3^477 ∧ 3^494 < groupSize 29 := by
  decide +kernel

#print axioms deficit
#print axioms exponent
#print axioms cutoff
#print axioms grouped
#print axioms grouped_real
#print axioms packet
end OrbArithmetic.Residual
