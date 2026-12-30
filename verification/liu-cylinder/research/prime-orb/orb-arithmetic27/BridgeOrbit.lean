import ConjAccess
import OrbApplication

/-! ## From the conjugacy-sensitive receiver to sparse control

The supported proof uses the OpenAI arithmetic, pressure and price library
at revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The choice of exponent is made for each direction, before the scale.
The two physical reports keep all words, including the short tail.
-/
noncomputable section
namespace OrbArithmetic.ByOrbit
open Filter NumberField Real FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction DigitSum FieldTarget.WordTrial Signed Cylinders
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K A : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}

theorem paired (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (d : ℕ) : PartialCap Q sa (H.restrict i) J := by
  intro C
  refine ⟨1,1,one_pos,?_⟩
  apply eventually_all.mpr
  intro g
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hr : 0 < (Directions.orbit g).card := Finset.card_pos.mpr ⟨_,Directions.self_mem g⟩
  have hc := sa.c_pos
  have hp : 0 < ((Directions.orbit g).card : ℝ) * sa.c^2 / Module.finrank ℚ K := by positivity
  filter_upwards [orbit_paid g hPF hred sa C (half_pos hp) (half_lt_self hp)] with s hs
  intro he E _ _ ι _ n _ V a y adm _
  let e := pack d (extra s.m)
  let t : Choices d (extra s.m) n := fun _ _ _ => ordinary d
  have bound := (hs he adm A277 A139 d e t).2.2.2.1
  exact ⟨_,totals A277 A139 e t,1,singleton (Cylinders.injective A277 A139 e t),by simp,
    bound.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast s.m_pos)
      (neg_nonpos.mpr (half_pos hp).le))⟩

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact no_excess_of_partial (circuits Q hq sa _ J) (paired hPF hred sa 3)

theorem control : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,?_⟩
  intro P
  have h := no_excess Q hq.le P
  rw [Scale.large, eventually_comap] at h
  exact ((tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually h).frequently

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms paired
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end OrbArithmetic.ByOrbit

