import HorizonChosen
import RateAnalytic
import RecoveryTower

/-! ## Two suppliers for the same price test

This supported layer uses the OpenAI math library at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {Q : DigitPrime K}
  {sa : ScaleParams}

namespace PriceBridge

/-- A strictly positive test floor suffices. The exponent may depend on K and the scale
parameters. Neither the witness nor the direction has to be fixed in advance. -/
theorem clash {C : ℕ} {E T : ℝ} (ht : 0 < T)
    (h : ∀ᶠ s in Scale.large Q.q sa, Horizon.PriceTest Q s C E T) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc := sa.c_pos
  have hp : 0 < sa.c^2 / Module.finrank ℚ K := by positivity
  have lim : Tendsto (fun s : Scale Q.q sa => (s.m : ℝ)) (Scale.large Q.q sa) atTop :=
    Scale.tendsto_m_real
  have small := (tendsto_rpow_neg_atTop (half_pos hp)).comp lim
  filter_upwards [h,analytic_joint Q sa C (half_pos hp) (half_lt_self hp),
    small.eventually (gt_mem_nhds ht)] with s htest ub hs
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,_,β,f,det,expensive⟩ := htest
  intro g he
  exact (not_le_of_gt hs) (expensive.trans (ub g he H i hPF adm J hred f det))

theorem to_control (h : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (Q : DigitPrime K), 1000000 ≤ Q.q → ∀ sa : ScaleParams,
      ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g) :
    AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,?_⟩
  intro P
  have ev := h Q hq.le P
  rw [Scale.large, eventually_comap] at ev
  exact ((tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually ev).frequently

#print axioms clash
#print axioms to_control
end PriceBridge

namespace ByFirst

omit [IsGalois ℚ K] in
/-- Depth zero consists of three signs. The price floor can be chosen arbitrarily. -/
theorem supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ C : ℕ, ∀ T : ℝ, ∃ E : ℝ, ∀ᶠ s in Scale.large Q.q sa, Horizon.PriceTest Q s C E T := by
  obtain ⟨C,h⟩ := Horizon.choose Q hq
  refine ⟨C,fun T => ?_⟩
  obtain ⟨b,_,late⟩ := h 0 T
  obtain ⟨B,D,cut⟩ := Varying.cutoff late
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((sa.J:ℝ)^D)).bound one_pos
  refine ⟨Thin.overhead Q (3^(0+1)*b),?_⟩
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev] with s hb hd
  apply cut s hb
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,h⟩ := supply Q hq sa
  obtain ⟨E,test⟩ := h 1
  exact PriceBridge.clash one_pos test

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms supply
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByFirst
end OrbArithmetic
