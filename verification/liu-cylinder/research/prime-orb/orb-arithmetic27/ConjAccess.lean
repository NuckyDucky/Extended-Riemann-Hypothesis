import ConjPower
import LayerAccess

/-! ## The prime excess and the class size pay for both literal reports -/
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

theorem orbit_cheap [IsGalois ℚ K] (g : Gal(K/ℚ))
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < (Directions.orbit g).card * sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y →
    ∀ {X : Type} (f : (Fin n → Word s.m) → X),
      observedGain (H.restrict i) J V lows y f ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [Directions.conjugacy Q sa C g ha cap] with s hs
  intro hex E _ _ ι _ n _ V lows y adm X f
  exact hs hex H i hPF adm J hred (f ∘ tuple Q s.m y)
    (fun _ _ h => congrArg f (funext fun j => congrArg (word Q s.m) (h j)))

theorem orbit_paid [IsGalois ℚ K] (g : Gal(K/ℚ))
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < (Directions.orbit g).card * sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y →
    ∀ (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
      [CharP P 277] [CharP R 139] (d : ℕ) (e : Packing d (extra s.m))
      (t : Choices d (extra s.m) n),
    let G := H.restrict i
    observedGain (m := s.m) G J V a y (before P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (before P R e t) ≤ (s.m:ℝ)^(-α) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) ≤ (s.m:ℝ)^(-α) ∧
    observedGain (m := s.m) G J V a y (first P R e t) ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [orbit_cheap g hPF hred sa C ha cap] with s hs
  intro hex E _ _ ι _ n _ V a y adm P R _ _ _ _ _ _ d e t
  exact ⟨unchanged (access P R e t),unchanged (injective P R e t),
    hs hex adm _,hs hex adm _,hs hex adm _⟩

#print axioms orbit_cheap
#print axioms orbit_paid
end OrbArithmetic.Cylinders
