import WidthBudget

/-! ## Bounded width supplies one price for all receivers

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders OrbArithmetic.Points OrbArithmetic.Sampling
open Signed Activation Activation.Extraction
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa}
  {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
variable {C : ℕ} {e T : ℝ}
attribute [local instance] Cylinders.p277 Cylinders.p139


/-- One constant pays for every precision at least one. -/
def bill (d : ℕ) (M : ℝ) : ℝ :=
  1 + Width.cost d M + 1/2 + (5+1/50)*exp (-1)

variable [IsGalois ℚ K] [IsAlgClosed A]

theorem offer_budget (hPF : H.ProductFormulaAt i) (ok : Ready Q (C+0) s)
    {M : ℝ} (pos : 0 ≤ M) (cap : effective (Q:=Q) s C e ≤ M) :
    Budget Q s H i C e (bill (Module.finrank ℚ K) M) := by
  intro n _ E ι _ _ _ V a y adm narrow g τ hτ
  have slim (k l) : WidthLE (y k l) (s.m*Q.c+M) := by
    rcases min_le_iff.mp cap with h|h
    · exact (narrow k l).mono (add_le_add le_rfl h)
    · exact (adm.height k l).mono (add_le_add le_rfl h)
  refine ⟨_,_,Width.receiver ok g pos hPF adm slim τ hτ,?_⟩
  unfold Width.price bill
  rw [pow_zero,div_one,add_zero]
  linarith only [exp_le_exp.mpr (neg_le_neg hτ)]

theorem sufficient (Q : DigitPrime K) (sa : ScaleParams) (hPF : H.ProductFormulaAt i)
    (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ M : ℝ, 0 ≤ M → ∀ e : ℝ, e ≤ M →
      Budget Q s H i C e (bill (Module.finrank ℚ K) M) := by
  filter_upwards [Points.ready Q sa (C+0)] with s ok
  intro M pos e he
  exact offer_budget hPF ok pos ((min_le_left ..).trans he)

#print axioms offer_budget
#print axioms sufficient
end OrbArithmetic.Spectrum
