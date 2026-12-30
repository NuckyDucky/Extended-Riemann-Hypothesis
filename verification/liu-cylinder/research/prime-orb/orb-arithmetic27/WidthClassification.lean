import WidthNecessary
import WidthSufficient

/-! ## The exact bounded price criterion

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

/-- Fix the external arithmetic and compatible prices first.
At every late scale one may choose the allowable width after the whole scale
is known. Even the prescribed single 277 reading tests its boundedness. -/
theorem threshold (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ T : ℝ,
      ∀ᶠ s in Scale.large Q.q sa, ∀ e : ℝ, FirstBound Q s (H.restrict i) J C e T →
        e ≤ limitWidth Q loss T := by
  obtain ⟨C₀,loss,event⟩ := necessary Q hq sa hPF hred
  refine ⟨C₀+1,loss,fun C hC T => ?_⟩
  have tall : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C by omega))
  filter_upwards [event C (by omega), tall.eventually (eventually_gt_atTop (limitWidth Q loss T))]
    with s h hi
  intro e f
  exact (min_le_iff.mp (h e T f)).resolve_right hi.not_ge

def UniformOn {α : Type} (L : Filter α) (P : α → ℝ → Prop) :=
  ∃ T : ℝ, ∀ᶠ s in L, P s T

/-- An exact boundedness classification. It holds on every subfilter of the
scale filter, so in particular on any prescribed cofinal sequence of scales. -/
theorem classification (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C →
    ∀ L : Filter (Scale Q.q sa), L ≤ Scale.large Q.q sa → ∀ e : Scale Q.q sa → ℝ,
      let fixed := UniformOn L (fun s => Budget Q s H i C (e s))
      let free := UniformOn L (fun s => Flexible Q s H i C (e s))
      let one := UniformOn L (fun s => FirstBound Q s (H.restrict i) J C (e s))
      let bounded := ∃ M : ℝ, ∀ᶠ s in L, e s ≤ M
      (fixed ↔ bounded) ∧ (free ↔ bounded) ∧ (one ↔ bounded) := by
  obtain ⟨C₀,loss,cap⟩ := threshold Q hq sa hPF hred
  refine ⟨C₀,?_⟩
  intro C hC L hL e fixed free one bounded
  have a : bounded → fixed := by
    rintro ⟨M,h⟩
    refine ⟨bill (Module.finrank ℚ K) (max 0 M),?_⟩
    filter_upwards [h,(sufficient Q sa hPF C).filter_mono hL] with s le ok
    exact ok _ (le_max_left ..) _ (le.trans (le_max_right ..))
  have b : fixed → free := by
    rintro ⟨T,h⟩
    exact ⟨T,h.mono fun _ v => Budget.flexible v⟩
  have c : free → one := by
    rintro ⟨T,h⟩
    exact ⟨T,h.mono fun _ v => Flexible.first_bound hred v⟩
  have d : one → bounded := by
    rintro ⟨T,h⟩
    refine ⟨limitWidth Q loss T,?_⟩
    filter_upwards [h,(cap C hC T).filter_mono hL] with s val ok
    exact ok _ val
  exact ⟨⟨d ∘ c ∘ b,a⟩,⟨d ∘ c,b ∘ a⟩,⟨d,c ∘ b ∘ a⟩⟩

#print axioms threshold
#print axioms classification
end OrbArithmetic.Spectrum
