import ResidualCells

/-! ## The integer ceiling loses strictly less than one bit overall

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

theorem load_le (hm : 0 < M) (k : ℕ) : loadAt k M ≤ units M k := by
  by_cases hk : k = 0
  · simp [hk,loadAt]
  rcases le_total k M with h|h
  · rw [loadAt,min_eq_left h,units_small hm (Nat.pos_of_ne_zero hk) h,
      div_self (Nat.cast_ne_zero.mpr hk),Nat.cast_one]
  · rw [loadAt,min_eq_right h,div_le_iff₀ (by positivity)]
    exact_mod_cast (units_cover (k:=k) hm)

theorem units_ratio (hm : 0 < M) (k : ℕ) :
    (units M k:ℝ) ≤ (2*M/(M+1) : ℝ) * loadAt k M := by
  by_cases hk : k = 0
  · have eq := (units_iff (k:=k) (j:=0) hm).mpr (by omega)
    rw [Nat.eq_zero_of_le_zero eq,hk]
    simp [loadAt]
  have hp : (1:ℝ) ≤ M := by exact_mod_cast hm
  rcases le_or_gt k M with h|h
  · rw [loadAt,min_eq_left h,units_small hm (Nat.pos_of_ne_zero hk) h,
      div_self (Nat.cast_ne_zero.mpr hk),Nat.cast_one,mul_one,le_div_iff₀ (by positivity)]
    linarith
  · have small : units M k * M + 1 ≤ k + M := by have := units_upper M k; omega
    have big : 2 ≤ units M k := by
      by_contra! he
      have := (units_iff (j:=1) hm).mp (show units M k ≤ 1 by omega)
      omega
    have h₁ : (units M k:ℝ) * M + 1 ≤ k + (M:ℝ) := by exact_mod_cast small
    have h₂ : (2:ℝ) ≤ units M k := by exact_mod_cast big
    rw [loadAt,min_eq_right h.le,div_mul_div_comm,le_div_iff₀ (by positivity)]
    have key : (units M k:ℝ) * (M + 1) ≤ 2 * k := by
      nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hp)]
    linear_combination (M:ℝ) * key

variable [Fintype S] [Fintype I]

theorem fractional_le (hm : 0 < M) (u : S → I) (f : S → T) :
    fractional u f M ≤ width u f M := by
  rw [width,Nat.cast_sum]
  exact Finset.sum_le_sum fun _ _ => load_le hm _

theorem width_ratio (hm : 0 < M) (u : S → I) (f : S → T) :
    (width u f M:ℝ) ≤ (2*M/(M+1) : ℝ) * fractional u f M := by
  rw [fractional,width,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => units_ratio hm _

#print axioms load_le
#print axioms units_ratio
#print axioms fractional_le
#print axioms width_ratio
end OrbArithmetic.Residual
