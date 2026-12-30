import WidthLocal
import FrobeniusConjugacy

/-! ## One exceptional set indexed only by conjugacy classes -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



open MeasureTheory

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {q : ℕ} {s : Scale q sa} {E : ℝ}


def allDirections (K : Type) [Field K] [NumberField K] (s : Scale q sa) (E : ℝ) :=
  ⋃ g : Gal(K/ℚ), exceptional s g E

def classes (K : Type) [Field K] [NumberField K] := Nat.card (ConjClasses Gal(K/ℚ))

lemma constant_on_class {g h : Gal(K/ℚ)} (eq : ConjClasses.mk g = ConjClasses.mk h) :
    exceptional s g E = exceptional s h E := by
  obtain ⟨u,e⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
  unfold exceptional sustained
  rw [← e,PrimePairs.FrobeniusConjugacy.primeWeight_conj]

theorem Bound.class_bound (h : Bound K s E) (he : 0 < E) :
    volume (allDirections K s E) ≤
      ENNReal.ofReal (((Module.finrank ℚ K:ℝ)*E) * classes K) := by
  let T := ConjClasses Gal(K/ℚ)
  let : Fintype T := Fintype.ofFinite _
  let f : T → Gal(K/ℚ) := Function.surjInv ConjClasses.mk_surjective
  have eq (t : T) : ConjClasses.mk (f t) = t := Function.surjInv_eq _ t
  let U : T → Set ℝ := fun t => exceptional s (f t) E
  have sub : allDirections K s E ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨ConjClasses.mk g,?_⟩
    dsimp only [U]
    rwa [constant_on_class (eq (ConjClasses.mk g))]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume U).trans ?_)
  refine le_trans (Finset.sum_le_sum (fun t _ => h.exceptional_le he (f t))) ?_
  have cnt : Fintype.card T = classes K := Nat.card_eq_fintype_card.symm
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cnt,ENNReal.ofReal_mul
    (show 0 ≤ (Module.finrank ℚ K:ℝ)*E by positivity),
    ENNReal.ofReal_natCast,mul_comm]

def dips (K : Type) [Field K] [NumberField K] (s : Scale q sa) (E : ℝ)
    (a b : ℝ) : Prop :=
  ∀ g : Gal(K/ℚ), ∃ y ∈ Set.Icc a b, s.core.weight (exp y) (primeWeight g) <
    log q / Module.finrank ℚ K + (threshold (Module.finrank ℚ K) E - log (min (b-a) 1))/s.m

lemma all_outside {a b x : ℝ} (ab : a < b) (dom : exp b ≤ s.b/s.X)
    (hx : x ∈ Set.Icc a b) (ho : x ∉ allDirections K s E) : dips K s E a b :=
  fun g => outside g ab dom hx (fun h => ho (Set.mem_iUnion.mpr ⟨g,h⟩))

/-- All widths, all locations and all directions outside the same exceptional set.
The witnessing point within a window may depend on its direction. -/
theorem all_windows [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (B D : ℕ) (E : ℝ), 0 < E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (((Module.finrank ℚ K:ℝ)*E)*classes K) ∧
        ∀ x ∉ U, ∀ a b : ℝ, a < b → exp b ≤ s.b/s.X → x ∈ Set.Icc a b →
          dips K s E a b := by
  obtain ⟨B,D,E,he,h⟩ := uniform Q hq
  refine ⟨B,D,E,he,?_⟩
  intro P s hb hd
  exact ⟨allDirections K s E,MeasurableSet.iUnion (fun g => Segment.measurable (sustained s g E)),
    Bound.class_bound (h s hb hd) he,fun _ ho _ _ hl ht hw => all_outside hl ht hw ho⟩

#print axioms constant_on_class
#print axioms Bound.class_bound
#print axioms all_outside
#print axioms all_windows
end OrbArithmetic.Width.Intervals
