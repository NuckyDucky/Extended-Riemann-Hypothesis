import ChannelOrder

/-! ## Finite price and exponential image growth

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
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

/-- A family may vary with scale, lane count and precision. -/
abbrev Family (q : ℕ) (sa : ScaleParams) :=
  Scale q sa → (n k b : ℕ) → (X : Type) → (Words b n → X) → Prop

def Capped (Q : DigitPrime K) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) (s : Scale Q.q sa) (n : ℕ) (F : Family Q.q sa) (T : ℝ) : Prop :=
  ∀ (k b : ℕ), overhead Q k ≤ C * √(log s.m) → 2^b ≤ Q.q^k →
  ∀ (X : Type) (f : Words b n → X), F s n k b X f →
  ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E}
    {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
  Admissible Q s C V a y → seen Q s.m k b G J V a y f ≤ T

def Growth (Q : DigitPrime K) (C : ℕ) (s : Scale Q.q sa) (n : ℕ) (F : Family Q.q sa) (D : ℝ) : Prop :=
  ∀ (k b : ℕ), overhead Q k ≤ C * √(log s.m) → 2^b ≤ Q.q^k →
  ∀ (X : Type) (f : Words b n → X), F s n k b X f →
    (Nat.card (Set.range f) : ℝ) ≤ exp (n * D)

lemma price_iff [NeZero n] {T : ℝ} (f : Words bits n → X) :
    price f n ≤ T ↔ (Nat.card (Set.range f) : ℝ) ≤ exp (n * (100*T)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp : 0 < Nat.card (Set.range f) := Nat.card_pos
  rw [← log_le_iff_le_exp (by positivity),price,div_le_iff₀ (by norm_num : (0:ℝ)<100), div_le_iff₀ hn]
  ring_nf

theorem quantitative (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
      ∀ (F : Family Q.q sa) (T : ℝ),
        (CenterLE G J → Growth Q C s n F (100*T) → Capped Q G J C s n F T) ∧
        (Capped Q G J C s n F T → Growth Q C s n F (100*(T+L))) := by
  obtain ⟨C₀,L,h⟩ := lower Q hq sa G J
  refine ⟨C₀,L,fun C hc => ?_⟩
  filter_upwards [h C hc] with s hs
  filter_upwards [hs] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  intro F T
  constructor
  · intro ord grow k b fit cap X f hf E ι _ _ _ V a y adm
    exact (ord.bound adm k f).trans ((price_iff f).mpr (grow k b fit cap X f hf))
  · intro paid k b fit cap X f hf
    obtain ⟨E,_,_,ι,_,V,a,y,u⟩ := hn.2 k fit
    apply (price_iff f).mp
    rw [← sub_le_iff_le_add]
    exact ((u.read le_rfl cap).2 X f).trans (paid k b fit cap X f hf u.adm)

#print axioms price_iff
#print axioms quantitative
end OrbArithmetic.Channel
