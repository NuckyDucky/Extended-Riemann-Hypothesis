import OrbAccess
import OrbDownstream

/-!
## Instantiate the actual two characteristics and close the comparison
The two deductions use exactly the original PartialCap interface.
The downstream deduction is separated from both price estimates.
-/
noncomputable section
namespace OrbArithmetic.Cylinders
open Filter NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction Activation.High DigitSum WordTrial
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false

local instance p277 : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
local instance p139 : Fact (Nat.Prime 139) := ⟨by decide +kernel⟩
abbrev A277 := AlgebraicClosure (ZMod 277)
abbrev A139 := AlgebraicClosure (ZMod 139)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem only277 (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact no_excess_of_partial (circuits Q hq sa _ J) (one_cap A277 A139 hq hPF hred sa 3)

theorem both277139 (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact no_excess_of_partial (circuits Q hq sa _ J) (pair_cap A277 A139 hq hPF hred sa 3)

theorem control : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,?_⟩
  intro P
  have h := both277139 Q hq.le P
  rw [Scale.large, eventually_comap] at h
  exact ((tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually h).frequently

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms only277
#print axioms both277139
#print axioms control
#print axioms field
#print axioms statement
end OrbArithmetic.Cylinders
