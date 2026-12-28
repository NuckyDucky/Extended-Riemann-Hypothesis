import WidthMarked
import RecoveryTower

/-! ## Fixed-width sparse control and historical recovery -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical



open OrbArithmetic.Points
open FieldTarget.PrimePairs
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- One fixed-width test, before the scale, floor on interval length, or direction. -/
theorem no_sustained_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨E,_,lateBound⟩ := late Q hq sa
  have tg : Tendsto (fun s : Scale Q.q sa => sa.c^2 * log s.m) (Scale.large Q.q sa) atTop :=
    (tendsto_log_atTop.comp Scale.tendsto_m_real).const_mul_atTop (pow_pos sa.c_pos 2)
  filter_upwards [lateBound,tg.eventually (eventually_ge_atTop (ceiling (Module.finrank ℚ K) E)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (E+surcharge K sa.c_pos))]
    with s hs hl hb g he
  obtain ⟨u,hu,low⟩ := hs.band (hl.trans (length_lower s)) g⁻¹
  exact low.not_ge ((add_le_add le_rfl (div_le_div_of_nonneg_right hb
    (Nat.cast_nonneg _))).trans (he u hu))

/-- Same sparse-control interface as RecoveryTower, with fixed-width signed observations. -/
theorem control : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,?_⟩
  intro P
  have h := no_sustained_excess Q hq.le P
  rw [Scale.large, eventually_comap] at h
  exact ((tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually h).frequently

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms no_sustained_excess
#print axioms control
#print axioms field
#print axioms statement
end OrbArithmetic.Width
