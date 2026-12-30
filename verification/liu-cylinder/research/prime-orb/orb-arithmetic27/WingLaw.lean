import WingRange

/-! ## Sharp leading constant for the worst receiver charge per lane

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open OrbArithmetic.Spectrum OrbArithmetic.Cylinders OrbArithmetic.Sampling Signed
open OrbArithmetic.Sectors
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
attribute [local instance] Cylinders.p277 Cylinders.p139
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}

def Difficult (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)) (C n : ℕ) (x lower : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Admissible Q s C V a y ∧
    (∀ j l, WidthLE (y j l) (s.m * Q.c + x)) ∧
    Displays Q s (H.restrict i) J n x lower V a y ∧
    lower < gain (H.restrict i) J V a y ∧
    ∀ (g : Gal(K/ℚ)) (h τ B : ℝ), Receiver Q H i V a y g h τ B →
      lower < B + (1/50)*exp (-τ)

/-- The upper intercept is fixed before the digit prime and prices.
The lower intercept and width threshold are fixed before C, scale, lane count and width. -/
theorem sharp (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K), 1000000 ≤ Q.q → ∀ (sa : ScaleParams)
    {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
    {J : ColdPrice (ZMod Q.q)}, H.ProductFormulaAt i → IsReduction (H.global i) Q.res J →
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C →
    ∀ᶠ s in Scale.large Q.q sa,
      (∀ e : ℝ, Budget Q s H i C e (tilt K (max 0 (effective (Q:=Q) s C e)) + F)) ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x : ℝ, Q.C + log 2 ≤ x → x ≤ C * √(log s.m) →
        Difficult Q s H i J C n x (tilt K x - L) := by
  obtain ⟨F,hF,upper⟩ := uniform_line K
  refine ⟨F,hF,?_⟩
  intro Q hq sa A _ _ H i J hPF red
  obtain ⟨C₀,L,low⟩ := lower Q hq sa (H.restrict i) J
  refine ⟨C₀,L,fun C hc => ?_⟩
  filter_upwards [upper Q sa C,low C hc] with s up lo
  refine ⟨up hPF,?_⟩
  filter_upwards [lo] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  refine ⟨hn.1,fun x hx fit => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,adm,narrow,displays,h⟩ := hn.2 x hx fit
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,narrow,displays,h,?_⟩
  intro g z τ B w
  let e := Signed.pack 3 (capacityBits Q x)
  let t : Choices 3 (capacityBits Q x) n := fun _ _ _ => Cylinders.ordinary 3
  exact (displays A277 A139 e t).2.2.trans_le
    (receiver_rate red w s _ (totals A277 A139 e t))

theorem necessity {x l T : ℝ} [NeZero n]
    (d : Difficult Q s H i J C n x l) (b : Flexible Q s H i C x T) :
    l < T := by
  obtain ⟨E,_,_,ι,_,V,a,y,adm,narrow,_,_,h⟩ := d
  obtain ⟨g,z,τ,B,⟨w⟩,hw⟩ := b adm narrow
  exact (h g z τ B w).trans_le hw

#print axioms sharp
#print axioms necessity
end OrbArithmetic.Half
