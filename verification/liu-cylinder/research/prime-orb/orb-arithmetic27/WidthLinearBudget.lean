import WidthLine
import WidthSufficient

/-! ## One intercept for a fixed field before choosing the prime or any prices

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


variable [IsGalois ℚ K] [IsAlgClosed A]

theorem linear_budget {w : ℝ} (st : Width.Stock K w)
    (hPF : H.ProductFormulaAt i) (ok : Ready Q (C+0) s)
    {M : ℝ} (pos : 0 ≤ M) (cap : effective (Q:=Q) s C e ≤ M) :
    Budget Q s H i C e ((Module.finrank ℚ K:ℝ)*M/100 + (Width.overhead (Module.finrank ℚ K) w+2)) := by
  intro n _ E ι _ _ _ V a y adm narrow g τ hτ
  have slim (k l) : WidthLE (y k l) (s.m*Q.c+M) := by
    rcases min_le_iff.mp cap with h|h
    · exact (narrow k l).mono (add_le_add le_rfl h)
    · exact (adm.height k l).mono (add_le_add le_rfl h)
  have low : 0 ≤ s.m * Q.c + M := by have := Q.c_pos; positivity
  refine ⟨_,_,Width.Start.linear (C:=C) (j:=0) (Width.start_empty Q s g pos) st ok low H i hPF adm slim τ,?_⟩
  unfold Width.linearBill
  rw [pow_zero,div_one,add_zero]
  linarith only [exp_le_one_iff.mpr (by linarith only [hτ] : -τ ≤ 0)]

theorem uniform_line (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa, ∀ {A : Type} [Field A] [IsAlgClosed A]
      {H : ColdPrice A} {i : K →+* A}, H.ProductFormulaAt i →
      ∀ e : ℝ, Budget Q s H i C e ((Module.finrank ℚ K:ℝ)*max 0 (effective (Q:=Q) s C e)/100 + F) := by
  obtain ⟨w,st⟩ := Width.stock Module.finrank_pos (identity_density K)
  refine ⟨Width.overhead (Module.finrank ℚ K) w+2,by unfold Width.overhead; positivity,?_⟩
  intro Q sa C
  filter_upwards [Points.ready Q sa (C+0)] with s ok
  intro A _ _ H i hPF e
  exact linear_budget st hPF ok (le_max_left ..) (le_max_right ..)

#print axioms linear_budget
#print axioms uniform_line
end OrbArithmetic.Spectrum
