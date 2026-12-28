import WidthInstall

/-! ## A width bound on every joint transcript, including the zero-excess case -/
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
open Activation.Extraction Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {A L ι : Type} [Field A] [IsAlgClosed A] {s : Scale Q.q sa}
  {C j n : ℕ} [NeZero n] [Finite L] [Nonempty L] [Fintype ι]
  {H : ColdPrice A} {i : K →+* A}
  {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
  {E x u : ℝ}

theorem receiver (ok : Ready Q (C+j) s) (g : Gal(K/ℚ)) (he : 0 ≤ E)
    (hPF : H.ProductFormulaAt i) (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) (t : ℝ) (ht : 1 ≤ t) :
    Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
      t (price s (Module.finrank ℚ K) j E 0 t)) :=
  install Q ok g he (start_empty Q s g he) H i hPF adm narrow t ht

theorem joint (ok : Ready Q (C+j) s) (g : Gal(K/ℚ)) (he : 0 ≤ E)
    (start : Start (Q := Q) s g E x u)
    (hPF : H.ProductFormulaAt i) (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤
      1/(s.m:ℝ)^j + u + cost (Module.finrank ℚ K) x + 1/2 := by
  let B := 1/(s.m:ℝ)^j + u + cost (Module.finrank ℚ K) x + 1/2
  have small : Tendsto (fun t : ℝ => B + (5+1/50) * exp (-t)) atTop (𝓝 B) := by
    simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ((5:ℝ)+1/50)).const_add B
  apply ge_of_tendsto small
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  obtain ⟨w⟩ := install Q ok g he start H i hPF adm narrow t ht
  have claim := w.joint hred f hf
  unfold price at claim
  unfold B
  linarith only [claim]

theorem universal (ok : Ready Q (C+j) s) (he : 0 ≤ E)
    (hPF : H.ProductFormulaAt i) (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤
      1/(s.m:ℝ)^j + cost (Module.finrank ℚ K) E + 1/2 := by
  simpa only [add_zero] using
    joint ok 1 he (start_empty Q s 1 he) hPF adm narrow hred f hf

#print axioms receiver
#print axioms joint
#print axioms universal
end OrbArithmetic.Width
