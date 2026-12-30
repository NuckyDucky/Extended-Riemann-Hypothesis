import TowerLabel

/-! ## The linear law extends through all the added digits

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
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
open OrbArithmetic.Channel
open OrbArithmetic.Sectors (tops)
def span (Q : DigitPrime K) (s : Scale Q.q sa) := available Q s (extra Q s)

theorem lower (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Span.Attained Q G J (fun z => span Q z.2) := by
  obtain ⟨I,L,h⟩ := Tower.labels Q hq G J
  refine ⟨I,L,?_⟩
  filter_upwards [h] with z hs
  let s := z.2
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun C hc slots room => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ := hn.2 C hc slots room _ id
  have eq : tops Q s.m slots y = ans := funext fun e => funext fun i => hval i e
  subst ans
  obtain ⟨D,ok⟩ := adm.admissible
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,D,ok,small,onto,lo⟩

theorem sharp (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K), 1000000 ≤ Q.q →
      ∀ {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
      {J : ColdPrice (ZMod Q.q)}, H.ProductFormulaAt i → IsReduction (H.global i) Q.res J →
        Span.Law Q H i J (fun z => span Q z.2) F := by
  obtain ⟨F,hF,h⟩ := Span.of_attained K
  refine ⟨F,hF,?_⟩
  intro Q hq A _ _ H i J pf red
  exact h Q pf red _ (lower Q hq _ _)

#print axioms lower
#print axioms sharp
end OrbArithmetic.Tower
