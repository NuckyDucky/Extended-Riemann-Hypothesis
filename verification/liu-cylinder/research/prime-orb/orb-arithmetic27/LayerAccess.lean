import LayerBound
import RateAnalytic

/-! ## A finite threshold for both actual cylinder reports -/
noncomputable section
namespace OrbArithmetic.Cylinders
open Filter NumberField Real FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction DigitSum FieldTarget.WordTrial Signed
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}
open Points
open Layers

theorem stacked_cheap [IsGalois ℚ K]
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {w F τ : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ τ)
    (cap : τ ≤ Layers.capacity K s w F) (high : BandExcess s g F)
    {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (adm : Admissible Q s C V a y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + w))
    {X : Type} (f : (Fin n → Word s.m) → X) :
    observedGain (H.restrict i) J V a y f ≤ 9*exp (-τ) :=
  Layers.joint Q ok g (analytic_core s g⁻¹) hw ht cap high H i hPF adm narrow J hred
    (f ∘ tuple Q s.m y)
    (fun _ _ h => congrArg f (funext fun j => congrArg (word Q s.m) (h j)))

theorem stacked_paid [IsGalois ℚ K]
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {w F τ : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ τ)
    (cap : τ ≤ Layers.capacity K s w F) (high : BandExcess s g F)
    {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (adm : Admissible Q s C V a y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + w))
    (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
      [CharP P 277] [CharP R 139] (d : ℕ) (e : Packing d (extra s.m))
    (t : Choices d (extra s.m) n) :
    let G := H.restrict i
    observedGain (m := s.m) G J V a y (before P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (before P R e t) ≤ 9*exp (-τ) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) ≤ 9*exp (-τ) ∧
    observedGain (m := s.m) G J V a y (first P R e t) ≤ 9*exp (-τ) := by
  exact ⟨unchanged (access P R e t),unchanged (injective P R e t),
    stacked_cheap hPF hred ok g hw ht cap high adm narrow _,
    stacked_cheap hPF hred ok g hw ht cap high adm narrow _,
    stacked_cheap hPF hred ok g hw ht cap high adm narrow _⟩

#print axioms stacked_cheap
#print axioms stacked_paid
end OrbArithmetic.Cylinders
