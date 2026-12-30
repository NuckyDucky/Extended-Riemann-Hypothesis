import ResidualSetting
import ResidualOdds

/-! ## Exact translation of a success target into the price formula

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
variable [Fintype E] [Fintype ι] {z : E → S} {L B α : ℝ}

def Offered (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E)
    (a : ι → Low Q E) (n : ℕ) (z : E → S) (u : S → I) (f : S → T) (M : ℕ) (α B : ℝ) :=
  ∃ U : View Plane E, Extension G J V a n B U ∧ Reliable z (key U) u f M α

theorem offered_iff (hm : 0 < M) (ha : 0 < α) (ha' : α ≤ 1) :
    Offered G J V a n z u f M α B ↔ Possible G J V a n z u f (effective M α) B := by
  unfold Offered Possible
  exact exists_congr fun _ => and_congr_right fun _ => reliable_iff hm ha ha'

variable [Fintype S] [Fintype I]

theorem randomized_price (hm : 0 < M) (ha : 0 < α) (ha' : α ≤ 1)
    (h : Priced G J V a n z u f (effective M α) L) :
    let W := width u f (effective M α)
    Offered G J V a n z u f M α (bill n W) ∧
    ∀ B, Offered G J V a n z u f M α B → bill n W ≤ L+B+log 2/n/100 := by
  refine ⟨(offered_iff hm ha ha').mpr h.1,fun B he => ?_⟩
  exact h.2 B ((offered_iff hm ha ha').mp he)

omit [Fintype I] [Fintype S] in
theorem Offered.mono {b c : ℝ} (h : Offered G J V a n z u f M α b) (hbc : b ≤ c) :
    Offered G J V a n z u f M α c := by
  obtain ⟨U,ext,p⟩ := h
  exact ⟨U,⟨ext.includes,ext.cost.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hbc (by positivity)))⟩,p⟩

#print axioms offered_iff
#print axioms randomized_price
#print axioms Offered.mono
end OrbArithmetic.Residual
