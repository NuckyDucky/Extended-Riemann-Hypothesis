import WidthBudget

/-! ## Even the prescribed first report puts a ceiling on width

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


def firstSlope := Radix.slope * (74/81)
lemma firstSlope_pos : 0 < firstSlope := mul_pos Radix.slope_pos (by norm_num)

/-- Recover a bound on the width directly from any ceiling on the first report. -/
def limitWidth (Q : DigitPrime K) (loss T : ℝ) :=
  max Q.C (Q.C + ((T+loss)/firstSlope+log Q.q+log 2)/(Module.finrank ℚ K:ℝ))

lemma limit_of_first {x loss T : ℝ} (h : firstSlope * amount Q x - loss < T) :
    x ≤ limitWidth Q loss T := by
  have h1 : amount Q x < (T+loss)/firstSlope := by
    rw [lt_div_iff₀ firstSlope_pos];linarith only [h]
  have d : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  refine le_trans ?_ (le_max_right ..)
  rw [← sub_le_iff_le_add',le_div_iff₀ d]
  unfold amount at h1
  linarith only [h1]

variable [IsGalois ℚ K] [IsAlgClosed A]

theorem necessary (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ C : ℕ, C₀ ≤ C →
      ∀ᶠ s in Scale.large Q.q sa, ∀ e T : ℝ, FirstBound Q s (H.restrict i) J C e T →
        effective (Q:=Q) s C e ≤ limitWidth Q loss T := by
  obtain ⟨C₀,loss,event⟩ := Spectrum.range Q hq sa hPF hred
  refine ⟨C₀,loss,fun C hc => ?_⟩
  filter_upwards [event C hc 1] with s data
  intro e T bound
  let x := effective (Q:=Q) s C e
  rcases le_total x Q.C with h|h
  · exact h.trans (le_max_left ..)
  obtain ⟨n,_,offer⟩ := data
  obtain ⟨E,_,_,ι,_,V,a,y,full,narrow,rates⟩ := offer x h (min_le_right ..)
  have slim (k l) : WidthLE (y k l) (s.m*Q.c+e) :=
    (narrow k l).mono (add_le_add le_rfl (min_le_left ..))
  have cost := bound full.sample.adm slim
  obtain ⟨_,_,_,first,_,_⟩ :=
    rates A277 A139 (Signed.pack 3 _) (fun _ _ _ => Cylinders.ordinary 3)
  exact limit_of_first (first.trans_le cost)

#print axioms limit_of_first
#print axioms necessary
end OrbArithmetic.Spectrum
