import LayerBound
import RateAnalytic

/-! ## A fixed additive surplus at any requested positive price -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
open private tlog height_error from OrbitSchedule

lemma long_enough (q : ℕ) (sa : ScaleParams) (C : ℕ) {d : ℕ} (hd : 0 < d)
    {τ : ℝ} (ht : 0 ≤ τ) :
    ∀ᶠ s in Scale.large q sa, required d (C*√(log s.m)) τ + 1 ≤ s.H.logLength := by
  let v : ℝ := (4*d+13+τ)*d+1
  have vp : 0 ≤ v := by unfold v;positivity
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error ((d:ℝ)*C+v) (pow_pos sa.c_pos 2))] with s hl h
  have t : 1 ≤ log s.m := hl
  have e := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr t) vp
  change (d*C+v)*√(log s.m)+2 ≤ sa.c^2 * log s.m at h
  unfold v at h e
  rw [required_eq]
  linarith only [h,e,length_lower s]

def marginAt (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (sa : ScaleParams)
    (ε : ℝ) := overhead K sa + log (1+9/ε)

theorem fixed_receiver (Q : DigitPrime K) (sa : ScaleParams)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
    BandExcess s g (C*√(log s.m) + marginAt K sa ε) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  let τ := log (1+9/ε)
  have ht : 0 ≤ τ := log_nonneg (le_add_of_nonneg_right (by positivity))
  have cheap : 9*exp (-τ) ≤ ε := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),exp_log (by positivity)]
    rw [mul_add,mul_div_cancel₀ _ hε.ne']
    linarith
  filter_upwards [ready Q sa (C+1),long_enough Q.q sa C hd ht] with s ok len
  intro g hot A _ _ H i hPF L ι _ _ _ n _ V lows y adm
  have he : 0 ≤ C * √(log s.m) := by positivity
  have cap : τ ≤ capacity K s (C*√(log s.m)) (C*√(log s.m) + marginAt K sa ε) :=
    capacity_iff.mpr ⟨len,by unfold marginAt τ;linarith⟩
  obtain ⟨B,hb,w⟩ := receiver Q ok g (analytic_core s g⁻¹) he ht cap hot H i hPF adm adm.height
  exact ⟨B,hb.trans cheap,w⟩

theorem fixed_joint (Q : DigitPrime K) (sa : ScaleParams)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
    BandExcess s g (C*√(log s.m) + marginAt K sa ε) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ ε := by
  filter_upwards [fixed_receiver Q sa C hε] with s hs
  intro g high A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g high H i hPF adm
  exact (w.joint hred f hf).trans hb

#print axioms long_enough
#print axioms fixed_receiver
#print axioms fixed_joint
end OrbArithmetic.Layers
