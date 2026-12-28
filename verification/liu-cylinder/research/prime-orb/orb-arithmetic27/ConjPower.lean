import ConjRate
import ConjBound

/-! ## The exponent records all supported Frobenius rotations -/
noncomputable section
namespace OrbArithmetic.Directions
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
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem powered (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) {k : ℕ} (hk : 0 < k)
    {α : ℝ} (ha : 0 < α) (cap : α < k*sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y → rotations (orbit g) y k →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ (s.m:ℝ)^(-α) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  apply eventually_all.mpr
  intro g
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hr : 0 < (orbit g).card := Finset.card_pos.mpr ⟨_,self_mem g⟩
  filter_upwards [ready Q sa (C+1), growth Q.q sa C hd hr cap,
    fits Q.q sa C hr α (overhead_one K sa)] with s ok length high hex A _ _ H i hPF L ι
      _ _ _ n _ V lows y adm rot
  have th : 0 ≤ α*log s.m + log 9 := add_nonneg
    (mul_nonneg ha.le (log_nonneg (by exact_mod_cast s.m_pos))) (log_nonneg (by norm_num))
  have he : 0 ≤ C*√(log s.m) := by positivity
  rw [← power s.m_pos α]
  exact receiver Q ok g (self_mem g) hk he th length
    (hot_orbit ((show Layers.BandExcess s g s.b from hex).mono high)) H i hPF adm adm.height rot

theorem powered_joint (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) {k : ℕ} (hk : 0 < k)
    {α : ℝ} (ha : 0 < α) (cap : α < k*sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y → rotations (orbit g) y k →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [powered Q sa C hk ha cap] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm rot J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm rot
  exact (w.joint hred f hf).trans hb

theorem conjugacy (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) (g : Gal(K/ℚ))
    {α : ℝ} (ha : 0 < α) (cap : α < (orbit g).card*sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ (s.m:ℝ)^(-α) := by
  have hp : 0 < (orbit g).card := Finset.card_pos.mpr ⟨_,self_mem g⟩
  filter_upwards [powered_joint Q sa C hp ha cap] with s hs hex A _ _ H i hPF L ι
      _ _ _ n _ V lows y adm
  exact hs g hex H i hPF adm (direct _ _)

#print axioms powered
#print axioms powered_joint
#print axioms conjugacy
end OrbArithmetic.Directions
