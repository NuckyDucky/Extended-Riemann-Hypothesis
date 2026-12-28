import OrbCluster
import OrbFixedSource

/-!
## Recover the regular core using a fixed signed instrument

This use of the signed word needs no prior lower bound for an individual
core. The blocking implication feeds the general recovery argument.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog eventually_log from OrbitSchedule
open private lo seed_pool from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem signed_block (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ Supply (Q := Q) s g C 0 1 := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := Thin.fixed_expensive Q hq P (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower 10
  refine ⟨I+3,?_⟩
  filter_upwards [large,assemble Transfer.transfer Q P (I+3) 0 0 (δ := 1)] with s hs hu
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,_,_,expensive⟩ := hs
  intro g supply
  obtain ⟨w⟩ := hu g supply (identity_density K) H i hPF adm
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  have hc := w.joint hred (Signed.report e ∘ Thin.words p Q s.m y)
    (fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q s.m) (h j)))
  have clash := (expensive e).trans hc
  simp only [pow_zero,div_one,zero_add,pow_one] at clash
  linarith only [clash,exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg s.m : (0:ℝ) ≤ _))]

theorem signed_core (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (s : Scale Q.q sa)
    (g : Gal(K/ℚ)) : AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g) :=
  base_from_sketch Q (signed_block Q hq) s g

#print axioms signed_block
#print axioms signed_core
end OrbArithmetic.Windows
