import HorizonChosen

/-!
# Testing the identical gain on the two sides of the comparison

The comparison interface and gain definition are from OpenAI math
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
This proof keeps the same sample, prices, low inputs, output and lane count.
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}

section
variable {L ι : Type} [Finite L] [Fintype ι] {n : ℕ}
  {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K}

theorem full (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane L)
    (a : ι → Low Q L) (y : Fin n → L → 𝓞 K) :
    jointGain G J V a n (fun l j => y j l) = gain G J V a y := rfl

theorem coarsen {β : Type} (f : L → β)
    (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain G J V a n f ≤ gain G J V a y := by
  unfold jointGain gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  apply J.center_mono
  intro u l l' he
  exact ⟨he.1,fun hu => hf l l' fun j => congrFun (he.2 hu) j⟩

/-- Every deterministic report has the same cap iff the complete tuple does. -/
theorem all_iff (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane L)
    (a : ι → Low Q L) (y : Fin n → L → 𝓞 K) (T : ℝ) :
    (∀ {β : Type} (f : L → β), (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
      jointGain G J V a n f ≤ T) ↔ gain G J V a y ≤ T :=
  ⟨fun h => h (fun l j => y j l) (fun _ _ e => funext e),
    fun h _ f hf => (coarsen f hf).trans h⟩
end

/-- A full tuple reaching a prescribed gain at one scale. -/
def AtGain (Q : DigitPrime K) (s : Scale Q.q P) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C : ℕ) (T : ℝ) : Prop :=
  ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (ι : Type) (_ : Fintype ι)
    (n : ℕ) (_ : NeZero n) (V : View Plane L) (a : ι → Low Q L) (y : Fin n → L → 𝓞 K),
    Admissible Q s C V a y ∧ T ≤ gain G J V a y

theorem unbounded_iff (Q : DigitPrime K) (P : ScaleParams) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) :
    UnboundedGain Q P G J ↔ ∃ C : ℕ, ∀ T : ℝ, ∀ᶠ s in Scale.large Q.q P,
      AtGain Q s G J C T := Iff.rfl

theorem compatible (Q : DigitPrime K) (s : Scale Q.q P) (C : ℕ) (T : ℝ) :
    Horizon.PriceTest Q s C (C * √(log s.m)) T ↔
      ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
        (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
          AtGain Q s (H.restrict i) J C T := by
  constructor
  · rintro ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,_,β,f,hf,lo⟩
    exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,L,inferInstance,inferInstance,ι,
      inferInstance,n,inferInstance,V,a,y,adm,lo.trans (coarsen f hf)⟩
  · rintro ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,lo⟩
    exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,L,inferInstance,inferInstance,ι,
      inferInstance,n,inferInstance,V,a,y,adm,adm.height,_,fun l j => y j l,
      fun _ _ e => funext e,lo⟩

#print axioms full
#print axioms coarsen
#print axioms all_iff
#print axioms unbounded_iff
#print axioms compatible
end PrimeOrb.Compare
