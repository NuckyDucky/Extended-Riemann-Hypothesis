import ArcMass

/-! ## Install directly from large log volume and obstruct costly observations -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem mass_install (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q sa} {C j : ℕ} (ok : Ready Q (C+j) s) (g : Gal(K/ℚ))
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : offset (Module.finrank ℚ K) E τ + 2*depth (C+j) s.m ≤ F)
    (high : ENNReal.ofReal (4*lengthNeeded (Module.finrank ℚ K) E τ) ≤
      volume (spike s (Module.finrank ℚ K) (primeWeight g⁻¹) F))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) (t : ℝ) (ht' : 1 ≤ t) :
    Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
      t (priceBound s j τ t)) :=
  point_install Q C j ok g (signed_core Q hq s g⁻¹) E τ he ht
    (of_mass ok.tall Module.finrank_pos he ht hf high) H i hPF adm narrow t ht'

def TestAt (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) (E : ℝ) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane L) (a : ι → Low Q L) (y : Fin n → L → 𝓞 K),
      Admissible Q s C V a y ∧
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) ∧
      ∃ (β : Type) (f : L → β), (∀ l l', (∀ j, y j l = y j l') → f l = f l') ∧
        10 ≤ jointGain (H.restrict i) J V a n f

theorem TestAt.bound {C : ℕ} {E F : ℝ} {s : Scale Q.q sa} (test : TestAt Q s C E)
    (hq : 1000000 ≤ Q.q) (ok : Ready Q (C+0) s) (he : 0 ≤ E)
    (hf : offset (Module.finrank ℚ K) E 0 + 2*depth (C+0) s.m ≤ F)
    (g : Gal(K/ℚ)) :
    volume (spike s (Module.finrank ℚ K) (primeWeight g) F) <
      ENNReal.ofReal (4*lengthNeeded (Module.finrank ℚ K) E 0) := by
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,expensive⟩ := test
  by_contra! high
  obtain ⟨w⟩ := mass_install Q hq (C := C) (j := 0) ok g⁻¹ he le_rfl hf
    (by rwa [inv_inv]) H i hPF adm narrow 1 le_rfl
  exact (under_ten s).not_ge (expensive.trans (w.joint hred f det))

omit [IsGalois ℚ K] in
theorem fixed_test (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (E : ℝ), 0 < E ∧ ∀ᶠ s in Scale.large Q.q sa, TestAt Q s C E := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := Thin.fixed_expensive Q hq sa (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower 10
  refine ⟨I+3,Thin.overhead Q (81*b),Thin.overhead_pos _ _,?_⟩
  filter_upwards [large] with s hs
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  exact ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,L,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,adm,narrow,_,
    Signed.report e ∘ Thin.words p Q s.m y,
    fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q s.m) (h j)),expensive e⟩

#print axioms mass_install
#print axioms TestAt.bound
#print axioms fixed_test
end OrbArithmetic.Points
