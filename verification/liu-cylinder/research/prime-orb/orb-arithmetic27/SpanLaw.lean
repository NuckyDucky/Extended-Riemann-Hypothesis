import SpanPrices

/-! ## The price per unit of extra width

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Span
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
open OrbArithmetic.Half (tilt)
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

def Attained (Q : DigitPrime K) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (R : Varying.Scales Q.q → ℝ) : Prop :=
  ∃ (I : ℕ) (L : ℝ), ∀ᶠ z in Varying.horizon Q.q, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ Room Q z.2 G J I n L (R z)

/-- One upper constant chosen before the digit prime. The lower loss does not
vary with the low-count exponent C, digit depth, number of lanes or height. -/
def Law (Q : DigitPrime K) (H : ColdPrice A) (i : K →+* A) (J : ColdPrice (ZMod Q.q))
    (R : Varying.Scales Q.q → ℝ) (F : ℝ) : Prop :=
  ∃ (I : ℕ) (L : ℝ), ∀ C : ℕ, I ≤ C → ∀ᶠ z in Varying.horizon Q.q,
    (∀ x : ℝ, 0 ≤ x → Cover Q z.2 H i C x (tilt K x + F)) ∧
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x : ℝ, Q.C ≤ x → x ≤ R z →
      Witness Q z.2 H i J C n x L

theorem of_attained (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K)
      {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
      {J : ColdPrice (ZMod Q.q)}, H.ProductFormulaAt i → IsReduction (H.global i) Q.res J →
      ∀ R, Attained Q (H.restrict i) J R → Law Q H i J R F := by
  obtain ⟨F,hF,up⟩ := upper K
  refine ⟨F,hF,?_⟩
  rintro Q A _ _ H i J pf red R ⟨I,L,lo⟩
  refine ⟨I,L,fun C hc => ?_⟩
  filter_upwards [up Q C,lo] with z u l
  refine ⟨u pf,?_⟩
  filter_upwards [l] with n hn
  let : NeZero n := ⟨hn.1.ne'⟩
  exact ⟨hn.1,fun _ hx hr => hn.2.witness red hc hx hr⟩

theorem sharp (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K), 1000000 ≤ Q.q →
      ∀ {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
      {J : ColdPrice (ZMod Q.q)}, H.ProductFormulaAt i → IsReduction (H.global i) Q.res J →
        Law Q H i J (fun z => available Q z.2) F := by
  obtain ⟨F,hF,h⟩ := of_attained K
  refine ⟨F,hF,?_⟩
  intro Q hq A _ _ H i J pf red
  exact h Q pf red _ (lower Q hq _ _)

#print axioms of_attained
#print axioms sharp
end OrbArithmetic.Span
