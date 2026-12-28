import OrbExceptions
import RecoveryTower

/-!
## Downstream check in the pinned historical analytic development

Use just the sparse control interface for this deduction. All arithmetic
inputs at that interface come from the signed Prime Orb argument.
-/
namespace OrbArithmetic.Downstream
open Filter NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.High ArtinPrimitiveRootsConjecture
open FieldTarget.PrimePairs
set_option linter.concreteInstances false
set_option maxRecDepth 5000

theorem control : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,?_⟩
  intro P
  have h := Windows.signed_no_excess Q hq.le P
  rw [Scale.large, eventually_comap] at h
  exact ((tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually h).frequently

theorem field (F : Type) [Field F] [NumberField F] : DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem reading : FieldTarget.Recovery.Line := FieldTarget.Recovery.line control

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion reading

#print DedekindZetaRH
#print _root_.ExtendedRiemannHypothesis.Statement
#print axioms control
#print axioms field
#print axioms reading
#print axioms statement
end OrbArithmetic.Downstream
