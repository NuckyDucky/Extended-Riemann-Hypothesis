import ChannelLabel
import ChannelCeiling
import WidthAlphabet

/-! ## One arithmetic example for all deterministic reports

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple decode)
variable {bits : ℕ}
open OrbArithmetic.Sectors (tops)

lemma same [Finite E] [Fintype ι] {Y : Type} {f : E → X} {g : E → Y}
    (e : ∀ x y, f x = f y ↔ g x = g y) :
    jointGain G J V a n f = jointGain G J V a n g := by
  have eq : View.copy finalSite f = View.copy finalSite g := by
    ext u x y
    rw [View.rel_copy,View.rel_copy,e]
  unfold jointGain
  rw [eq]

lemma price_comp {T S : Type} (f : T → X) {z : S → T} (hz : Function.Surjective z) :
    price (f ∘ z) n = price f n := by
  have eq : Set.range (f ∘ z) = Set.range f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨z y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨t,rfl⟩ := hz y
      exact ⟨t,rfl⟩
  unfold price
  rw [eq]

/-- The sample is chosen before any decision tree or output type. -/
structure Universal (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C slots : ℕ) (loss : ℝ) {E ι : Type} [Finite E] [Fintype ι] (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  adm : Admissible Q s C V a y
  small : ∀ i e, WidthLE (y i e) (limit slots Q s.m)
  onto : Function.Surjective (tops Q s.m slots y)
  all : ∀ (X : Type) (f : (Fin n → ZMod (Q.q^slots)) → X),
    price f n - loss ≤ jointGain G J V a n (f ∘ tops Q s.m slots y)

theorem lower (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ slots : ℕ, overhead Q slots ≤ C * √(log s.m) →
      ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
        Universal Q s G J C slots loss V a y := by
  obtain ⟨C₀,L,h⟩ := labels Q hq sa G J
  refine ⟨C₀,L,fun C hc => ?_⟩
  filter_upwards [h,room_eventually Q sa C] with s hs room
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun slots fit => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ :=
    hn.2 C hc slots (fit.trans room) fit _ id
  have eq : tops Q s.m slots y = ans := funext fun e => funext fun i => hval i e
  subst ans
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,small,onto,lo⟩

#print axioms same
#print axioms price_comp
#print axioms lower
end OrbArithmetic.Channel
