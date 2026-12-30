import WidthRates

/-! ## Simultaneous upper and lower rates across all available widths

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

open OrbArithmetic.Cylinders
open OrbArithmetic.Points
open Signed Activation Activation.Extraction
attribute [local instance] readKnowledge
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}

/-- First fix the cold prices. Only then choose the asymptotic width and precision.
The same number of input rows works at every real width in the range. -/
theorem range (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ j : ℕ,
    ∀ᶠ s in Scale.large Q.q sa, ∃ (n : ℕ) (_ : NeZero n),
    ∀ x : ℝ, Q.C ≤ x → x ≤ C * √(log s.m) →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Full Q s (H.restrict i) J C (places Q x) (capacityBits Q x) loss n V a y ∧
      (∀ j l, WidthLE (y j l) (s.m * Q.c + x)) ∧
      Rates Q s (H.restrict i) J j x loss V a y := by
  obtain ⟨C₀,loss,h⟩ := hold_all Q hq sa (H.restrict i) J
  refine ⟨C₀,loss,fun C hC j => ?_⟩
  filter_upwards [h,Points.ready Q sa (C+j),room_eventually Q sa C] with s m ok room
  obtain ⟨n,_,all⟩ := m
  refine ⟨n,inferInstance,fun x hx hi => ?_⟩
  have le := (places_fit hx).trans hi
  obtain ⟨E,_,_,ι,_,V,a,y,u⟩ := all C hC _ _ (le.trans room) le (bits_fit Q x)
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,u,?_,u.prices hx ok hPF hred⟩
  intro j l
  exact (u.sample.narrow j l).mono (add_le_add le_rfl (places_fit hx))

#print axioms range
end OrbArithmetic.Spectrum
