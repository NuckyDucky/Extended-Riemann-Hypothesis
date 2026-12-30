import ChannelLaw

/-! ## The capacity fraction of a complete first report

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

def ceilingFraction := log 7 / (3 * log 2)

def fraction (d : ℕ) := ceilingFraction - (log 7 - log 6)/(3^(d+1) * log 2)

lemma fraction_eq (d : ℕ) : fraction d * (3^(d+1) * log 2) =
    log (6 * 7^(3^d-1) : ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 1 ≤ 3^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_sub h₃,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,fraction,ceilingFraction]
  rw [pow_succ]
  field_simp
  ring

lemma fraction_pos (d : ℕ) : 0 < fraction d := by
  have h : 1 < (6 * 7^(3^d-1):ℝ) :=
    one_lt_mul_of_lt_of_le (by norm_num) (one_le_pow₀ (by norm_num))
  have p := log_pos h
  rw [← fraction_eq] at p
  have ht : 0 < log 2 := log_pos (by norm_num)
  exact pos_of_mul_pos_left p (by positivity)

lemma fraction_lt (d : ℕ) : fraction d < ceilingFraction := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) < 7))
  exact sub_lt_self _ (by positivity)

lemma ceilingFraction_lt : ceilingFraction < 1 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have e := log_lt_log (by norm_num : (0:ℝ)<7) (by norm_num : (7:ℝ)<2^(3:ℕ))
  rw [log_pow] at e
  rw [ceilingFraction,div_lt_one (by positivity)]
  exact_mod_cast e

lemma fraction_inc : StrictMono fraction := by
  intro j k h
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) < 7))
  unfold fraction
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_left h₃ (by positivity)
    (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) h₂)

lemma fraction_lim : Tendsto fraction atTop (𝓝 ceilingFraction) := by
  have hd : Tendsto (fun d : ℕ => (3:ℝ)^(d+1) * log 2) atTop atTop := by
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (log_pos (by norm_num))
  unfold fraction
  simpa only [sub_zero] using (tendsto_const_nhds (x:=ceilingFraction)).sub
    ((tendsto_const_nhds (x:=log 7 - log 6)).div_atTop hd)

def rest (d bits : ℕ) := (1 - fraction d) * bothCost (bits%3^(d+1))

theorem split (d bits : ℕ) :
    firstCost d bits = fraction d * bothCost bits + rest d bits := by
  have h := extra_formula d bits
  have e : (bits:ℝ) = ↑(bits%3^(d+1)) + (3:ℝ)^(d+1) * ↑(bits/3^(d+1)) := by
    exact_mod_cast (Nat.mod_add_div bits (3^(d+1))).symm
  rw [extraCost,miss,← fraction_eq] at h
  unfold rest bothCost
  unfold bothCost at h
  linear_combination - h + ((1-fraction d)*log 2/100) * e

theorem rest_bound (d bits : ℕ) :
    0 ≤ rest d bits ∧ rest d bits < bothCost (3^(d+1)) := by
  have lt := (fraction_lt d).trans ceilingFraction_lt
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  unfold rest bothCost
  constructor
  · exact mul_nonneg (sub_nonneg.mpr lt.le) (by positivity)
  · refine lt_of_le_of_lt
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ (fraction_pos d).le)) ?_
    gcongr
    exact Nat.mod_lt _ (by positivity)

#print axioms fraction_eq
#print axioms fraction_pos
#print axioms fraction_lt
#print axioms ceilingFraction_lt
#print axioms fraction_inc
#print axioms fraction_lim
#print axioms split
#print axioms rest_bound
end OrbArithmetic.Channel
