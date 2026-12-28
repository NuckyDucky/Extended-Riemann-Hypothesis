import ResidualRich
import TowerLaw

/-! ## All weights and all extensions on the extended arithmetic range

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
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

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open OrbArithmetic.Sectors (tops)
open OrbArithmetic.Thin
variable {S : Type} [Fintype S] [Nonempty S] {ρ L : ℝ} {slots : ℕ}

def Built (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots n : ℕ) (ρ L : ℝ)
    (w : S → Fin n → ZMod (Q.q^slots)) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) (ans : E → S),
    Span.Allowed Q s C (overhead Q slots) V a y ∧
      (∀ i e, WidthLE (y i e) (Radix.limit slots Q s.m)) ∧
      tops Q s.m slots y = w ∘ ans ∧ Rich G J V a n ρ L ans

theorem build (hn : 0 < n) (hρ : 1 < ρ) (w : S → Fin n → ZMod (Q.q^slots))
    (h : ∀ (T : Type) [Finite T] [Nonempty T] (v : T → Fin n → ZMod (Q.q^slots)),
      Span.Labels Q s G J C slots n L v) :
    Built Q s G J C slots n ρ L w := by
  obtain ⟨R,hR,room⟩ := large S hρ
  obtain ⟨E,_,_,ι,_,V,a,y,z,adm,small,high,onto,price⟩ :=
    h (S × Fin (R+1)) (w ∘ Prod.fst)
  let := Fintype.ofFinite E
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,Prod.fst ∘ z,
    adm,small,?_,amplify hn hρ hR room z onto price⟩
  exact funext fun e => funext fun i => high i e

theorem labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (L : ℝ), ∀ᶠ z in Varying.horizon Q.q, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, I ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ Tower.span Q z.2 →
    ∀ (S : Type) [Fintype S] [Nonempty S] (w : S → Fin n → ZMod (Q.q^slots))
      (ρ : ℝ), 1 < ρ → Built Q z.2 G J C slots n ρ L w := by
  obtain ⟨I,L,h⟩ := Tower.labels Q hq G J
  refine ⟨I,L,?_⟩
  filter_upwards [h] with z hs
  filter_upwards [hs] with n hn
  exact ⟨hn.1,fun C hc slots room S _ _ w _ hρ => build hn.1 hρ w (hn.2 C hc slots room)⟩

#print axioms build
#print axioms labels
end OrbArithmetic.Residual
