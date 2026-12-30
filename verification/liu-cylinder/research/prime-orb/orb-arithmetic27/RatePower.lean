import RateInstall
import RatePrice

/-! ## A quantitative receiver from the actual excess -/
noncomputable section
namespace OrbArithmetic.Points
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem length_install (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {E F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ slack s (Module.finrank ℚ K) E)
    (hf : demand s (Module.finrank ℚ K) (C+1) ≤ F)
    (high : ∀ u ∈ s.H.carrier, log Q.q/Module.finrank ℚ K + F/s.m ≤
        s.core.weight (u/s.X) (primeWeight g⁻¹))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) :
    ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-slack s (Module.finrank ℚ K) E) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact ⟨_,bill hd he s,measured Q hq (j := 1) ok g he ht
    ((area_debit ok.tall hd he ht).trans hf)
    (by rw [slack_exact s hd];exact band_volume high) H i hPF adm narrow s.m
    (by exact_mod_cast s.m_pos)⟩

theorem power_receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ (s.m:ℝ)^(-α) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [ready Q sa (C+1),demand_fits Q.q sa hd (C+1),
    slack_growth Q.q sa (Module.finrank ℚ K) C cap] with s ok fits grow g high A _ _ H i
      hPF L ι _ _ _ n _ V lows y adm
  have hL : 0 ≤ log s.m := log_nonneg (by exact_mod_cast s.m_pos)
  have he : 0 ≤ C*√(log s.m) := by positivity
  have ht := le_trans (add_nonneg (mul_nonneg ha.le hL)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 9))) grow
  refine ⟨_,slack_price hd he grow,?_⟩
  exact measured Q hq (j := 1) ok g he ht ((area_debit ok.tall hd he ht).trans fits)
    (by rw [slack_exact s hd];exact band_volume high) H i hPF adm adm.height s.m
    (by exact_mod_cast s.m_pos)

theorem power_joint (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [power_receiver Q hq sa C ha cap] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.joint hred f hf).trans hb

#print axioms length_install
#print axioms power_receiver
#print axioms power_joint
end OrbArithmetic.Points
