import ResidualFraction
import ResidualRounding
import ResidualPurchase
import ResidualRich

/-! ## The arithmetic price of a retained answer with external information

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
variable [Fintype I] [Fintype S] [Nonempty S] [Fintype E]
  {B L ρ : ℝ} {U : View Plane E} {z : E → S}

theorem Plan.capacity (p : Plan z (key U) u f M) (hm : 0 < M)
    (cov : Fractional (block (key U) z) (ρ * factor n (L+B))) (hρ : 0 < ρ) :
    (width u f M:ℝ) ≤ (2*M/(M+1) * ρ) * factor n (L+B) := by
  rw [mul_assoc]
  exact (width_ratio hm u f).trans (mul_le_mul_of_nonneg_left
    (p.bound hm (mul_pos hρ (factor_pos ..)).le cov) (by positivity))

lemma to_price {M : ℕ} (hm : 0 < M) (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (h : (M:ℝ) ≤ x * factor n L) :
    bill n M ≤ L + log x / n / 100 := by
  have np : (0:ℝ) < n := by positivity
  have c := log_le_log (by positivity) h
  rw [log_mul hx.ne' (factor_pos ..).ne',factor,log_exp] at c
  have eq : bill n M - log x / n / 100 ≤ L := by
    rw [bill,← sub_div,← sub_div,div_le_iff₀ (by norm_num : (0:ℝ)<100),div_le_iff₀ np]
    linarith only [c]
  linarith only [eq]

theorem Plan.lower (p : Plan z (key U) u f M) (hm : 0 < M) (hn : 0 < n)
    (hρ : 0 < ρ) (cov : Fractional (block (key U) z) (ρ * factor n (L+B))) :
    bill n (width u f M) ≤ L + B + log (2*M/(M+1) * ρ) / n / 100 :=
  to_price (width_pos u f hm) hn (by positivity) (p.capacity hm cov hρ)

theorem Plan.price [Fintype ι] (p : Plan z (key U) u f M) (hm : 0 < M) (hn : 0 < n)
    (hρ : 0 < ρ) (rich : Rich G J V a n ρ L z)
    (ext : Extension G J V a n B U) :
    bill n (width u f M) ≤ L + B + log (2*M/(M+1) * ρ) / n / 100 :=
  p.lower hm hn hρ (rich.cover U B ext).2

#print axioms Plan.capacity
#print axioms to_price
#print axioms Plan.lower
#print axioms Plan.price
end OrbArithmetic.Residual
