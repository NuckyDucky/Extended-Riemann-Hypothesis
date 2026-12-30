import OrbCheap
import OrbPrior

/-!
## Direct specialization to the Prime Orb sketch

Each complete block of 61 active binary coordinates is read by its 35
ternary linear forms. The same upper bound works for every Reader.
-/
namespace OrbArithmetic
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget.WordTrial
set_option linter.concreteInstances false

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}

lemma sketch_factors {L : Type} {m n : ℕ} (Q : DigitPrime K)
    (y : Fin n → L → 𝓞 K) (D : Sketch.Reader) (j : Fin n) (l l' : L)
    (h : y j l = y j l') :
    Sketch.sketch D (tuple Q m y l) j = Sketch.sketch D (tuple Q m y l') j := by
  funext k
  simp only [Sketch.sketch,tuple,h]

variable [Mask.Law] [Sensors.Law] [Gain.Law]

theorem sketch_upper (tr : Transfer.Theorem) (bands : Bands K)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y → ∀ D : Sketch.Reader,
    observedGain (H.restrict i) J V lows y (Sketch.sketch (m := s.m) D) ≤ ε := by
  filter_upwards [upper tr bands Q sa C hε] with s hu
  intro g exc E _ _ ι _ n _ V lows y adm D
  exact hu g exc H i hPF adm J hred (fun j e => Sketch.sketch D (tuple Q s.m y e) j)
    (sketch_factors Q y D)

/-- The precise receiver type in the prior Prime Orb bridge. -/
theorem sketch_cap (tr : Transfer.Theorem) (bands : Bands K)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) : Sketch.Cap Q sa (H.restrict i) J := by
  obtain ⟨D⟩ := Sketch.existsReader
  intro C
  refine ⟨1,?_⟩
  filter_upwards [sketch_upper tr bands hPF hred sa C one_pos] with s hs
  intro g exc E _ _ ι _ n _ V lows y adm _
  exact ⟨D,hs g exc adm D⟩

theorem exclude_with_sketch (tr : Transfer.Theorem) (bands : Bands K)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (circuits : HasDigitCircuits Q sa (H.restrict i) J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  Sketch.no_excess_of_sketch circuits (sketch_cap tr bands hPF hred sa)

#print axioms sketch_upper
#print axioms sketch_cap
#print axioms exclude_with_sketch
end OrbArithmetic
