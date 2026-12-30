import ResidualBuild

/-! ## Full arithmetic labels support every affordable extension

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
variable {slots : ℕ} {ρ L : ℝ}

def Full (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots n : ℕ) (ρ L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Span.Allowed Q s C (overhead Q slots) V a y ∧
    (∃ D : ℕ, Universal Q s G J D slots L V a y) ∧
    Rich G J V a n ρ L (tops Q s.m slots y)

theorem full (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (L : ℝ), ∀ᶠ z in Varying.horizon Q.q, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, I ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ Tower.span Q z.2 →
    ∀ (ρ : ℝ), 1 < ρ → Full Q z.2 G J C slots n ρ L := by
  obtain ⟨I,L,h⟩ := labels Q hq G J
  refine ⟨I,L,?_⟩
  filter_upwards [h] with z hs
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun C hc slots room ρ hρ => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,rich⟩ :=
    hn.2 C hc slots room _ id ρ hρ
  change tops Q z.2.m slots y = ans at hval
  subst ans
  obtain ⟨D,ok⟩ := adm.admissible
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,
    ⟨D,ok,small,rich.onto,rich.lower⟩,rich⟩

#print axioms full
end OrbArithmetic.Residual
