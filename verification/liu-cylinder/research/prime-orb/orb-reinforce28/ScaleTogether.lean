import ScaleUniform
import MovingBand

/-!
## Coexistence on moving bands

The quantifier order is part of the assertion. The prices, gain and
lengths are chosen once. Only the dilation parameter, scale and sample
are chosen in response to the requested size, width and excess.
-/
noncomputable section
namespace OrbArithmetic.Moving
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000
open OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
open PrimeOrb.Charge (first)
open PrimeOrb.Pulse (copies)
open OrbArithmetic.Channel

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {j : ℕ}

theorem coexist (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (hj : 100000 ≤ j) :
    ∃ (H : ColdPrice (AlgebraicClosure ℚ)) (i : K →+* AlgebraicClosure ℚ)
      (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (C I I' : ℕ) (M V L T : ℝ), 0 < T ∧
      first Q.q L + 200 * copies Q.q ≤ first Q.q V ∧
      first Q.q V + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ first Q.q M ∧
    ∀ (B : ℕ) (R δ : ℝ), 0 < δ →
      ∃ (P : ScaleParams) (s : Scale Q.q P), P.J = j ∧ P.c < δ ∧ B ≤ s.b ∧
        s.H.card = 1 ∧ Strong K s R ∧ (∀ g : Gal(K/ℚ), s.Excess g) ∧
        Horizon.PriceTest Q s C (Thin.overhead Q (first Q.q L)) T ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ k : ℕ, first Q.q L ≤ k → k ≤ first Q.q M →
          Nested Q s (H.restrict i) J C n k (first Q.q L) (L + remainder Q I I' s) T := by
  obtain ⟨H,i,J,pf,red,C,I,I',M,V,L,T,pos,a,b,b₀,late⟩ := Feasible.uniform Q hq hj
  refine ⟨H,i,J,pf,red,C,I,I',M,V,L,T,pos,a,b,?_⟩
  intro B R δ dp
  obtain ⟨P,s,e,small,big,card,hi,ex⟩ :=
    large K Q.prime_q (Sharp.h_one Q hq) hj (max b₀ B) R dp
  obtain ⟨fit,tail⟩ := late P e s ((le_max_left _ _).trans big)
  have bound (k) (hk : k ≤ first Q.q M) :
      Thin.overhead Q k ≤ (C:ℝ) * √(log s.m) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) Q.c_pos.le) le_rfl) fit
  refine ⟨P,s,e,small,(le_max_right _ _).trans big,card,hi,ex,?_,?_⟩
  · obtain ⟨n,hn,h⟩ := tail.exists
    have : NeZero n := ⟨hn.ne'⟩
    have le : first Q.q L ≤ first Q.q M := by omega
    exact Nested.test pf red (h _ le_rfl (bound _ le)) _ le
  · filter_upwards [tail] with n hn
    exact ⟨hn.1,fun k lo hi => hn.2 k lo (bound k hi)⟩

#print axioms coexist
end OrbArithmetic.Moving
