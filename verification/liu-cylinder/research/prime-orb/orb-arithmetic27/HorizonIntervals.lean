import HorizonChosen
import WidthEvery

/-! ## One bounded exceptional set for all window lengths and all directions

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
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
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable [IsGalois ℚ K]

open OrbArithmetic.Width.Intervals

/-- Every finite disjoint family, without a common interval width or a common surplus.
The first display on complete 81-sign blocks is the only observation used here. -/
theorem families (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ z in Varying.horizon Q.q, Bound K z.2 E := by
  obtain ⟨C,h⟩ := Horizon.choose Q hq
  obtain ⟨b,_,late⟩ := h 3 (4 + Width.cost (Module.finrank ℚ K) 0)
  refine ⟨Thin.overhead Q (3^(3+1)*b), Thin.overhead_pos _ _, ?_⟩
  filter_upwards [late,Varying.ready Q (C+0)] with z test ok
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,expensive⟩ := test
  exact reject (C := C) ok (Thin.overhead_pos _ _).le hPF hred adm narrow f det expensive

theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (B D : ℕ) (E : ℝ), 0 < E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
        Bound K s E := by
  obtain ⟨E,he,h⟩ := families Q hq
  obtain ⟨B,D,hb⟩ := Varying.cutoff h
  exact ⟨B,D,E,he,hb⟩

/-- All widths, all locations and all directions outside the same exceptional set.
The witnessing point within a window may depend on its direction. -/
theorem all_windows (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (B D : ℕ) (E : ℝ), 0 < E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (((Module.finrank ℚ K:ℝ)*E)*classes K) ∧
        ∀ x ∉ U, ∀ a b : ℝ, a < b → exp b ≤ s.b/s.X → x ∈ Set.Icc a b →
          dips K s E a b := by
  obtain ⟨B,D,E,he,h⟩ := Horizon.uniform Q hq
  refine ⟨B,D,E,he,?_⟩
  intro P s hb hd
  exact ⟨allDirections K s E,MeasurableSet.iUnion (fun g => Segment.measurable (sustained s g E)),
    Bound.class_bound (h s hb hd) he,fun _ ho _ _ hl ht hw => all_outside hl ht hw ho⟩

#print axioms families
#print axioms uniform
#print axioms all_windows
end OrbArithmetic.Horizon
