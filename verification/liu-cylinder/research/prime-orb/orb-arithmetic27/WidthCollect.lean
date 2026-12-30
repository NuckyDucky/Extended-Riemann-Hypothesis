import WidthSegments

/-! ## Packing a finite union from the left -/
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

namespace Segment

/-- A finite collection of subintervals with a separate budget for the widths
of the intervals in which the price was assumed. -/
def Select (P : Segment → Prop) (c B A : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : Family I) (f : I → Segment),
    (∀ j, P (f j)) ∧
    (∀ j, c ≤ R.l j) ∧
    (∀ j, (f j).l ≤ R.l j) ∧
    (∀ j, R.l j + R.w j ≤ (f j).r) ∧
    B ≤ ∑ j, R.w j ∧ (∑ j, (f j).len) ≤ A

variable {s : Finset Segment} {c x B A : ℝ} {P : Segment → Prop} {i : Segment}

lemma one (hi : P i) (hc : c ≤ x) (he : i.l ≤ x) (hx : x < i.r)
    (hb : B ≤ i.r-x) (ha : i.len ≤ A) : Select P c B A := by
  let R : Family Unit := ⟨fun _ => x,fun _ => i.r-x,
    fun _ => sub_pos.mpr hx,fun j k h => (h (Subsingleton.elim _ _)).elim⟩
  refine ⟨Unit,inferInstance,R,fun _ => i,fun _ => hi,fun _ => hc,fun _ => he,?_,?_,?_⟩
  · intro j
    change x + (i.r-x) ≤ i.r
    linarith
  · simpa [R] using hb
  · simpa using ha

lemma prepend (hi : P i) (hc : c ≤ x) (he : i.l ≤ x) (hx : x < i.r)
    {D : ℝ} (h : Select P i.r (B-(i.r-x)) D) (size : i.len+D ≤ A) :
    Select P c B A := by
  obtain ⟨I,inst,R,f,good,lower,left,right,full,price⟩ := h
  let L : Option I → ℝ := fun j => j.elim x R.l
  let W : Option I → ℝ := fun j => j.elim (i.r-x) R.w
  let F : Option I → Segment := fun j => j.elim i f
  have top : x + (i.r-x) = i.r := by ring
  have pos : ∀ j, 0 < W j
    | none => sub_pos.mpr hx
    | some j => R.pos j
  have sep : ∀ j k, j ≠ k → L j + W j ≤ L k ∨ L k + W k ≤ L j := by
    rintro (_|j) (_|k) h
    · exact (h rfl).elim
    · exact Or.inl (top.trans_le (lower k))
    · exact Or.inr (top.trans_le (lower j))
    · exact R.sep j k (mt (congrArg some) h)
  refine ⟨Option I,inferInstance,⟨L,W,pos,sep⟩,F,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|j)
    · exact hi
    · exact good j
  · rintro (_|j)
    · exact hc
    · exact hc.trans (hx.le.trans (lower j))
  · rintro (_|j)
    · exact he
    · exact left j
  · rintro (_|j)
    · exact top.le
    · exact right j
  · rw [Fintype.sum_option]
    change B ≤ i.r-x + ∑ j, R.w j
    linarith only [full]
  · rw [Fintype.sum_option]
    exact (add_le_add le_rfl price).trans size

lemma smaller (hi : i ∈ s) : rest s i.r ⊂ s := by
  refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h hi)).2

/-- At a cut x, the loss x-l is charged to a portion of the original
union which cannot be visited again. -/
theorem collect (s : Finset Segment) (hs : ∀ i ∈ s, P i) (hc : ∀ j ∈ s, c < j.r)
    (hb : 0 < B) (large : B ≤ volume.real (tail s c)) :
    Select P c B (B + volume.real (whole s)) := by
  induction s using Finset.strongInductionOn generalizing c B with
  | _ s ih =>
    obtain ⟨i,hi,least,later⟩ := chooseFirst hb large
    let x := max c i.l
    have h := hc i hi
    have hx : x < i.r := max_lt h i.lt
    by_cases paid : B ≤ i.r-x
    · exact one (hs _ hi) (le_max_left ..) (le_max_right ..) hx paid
        ((before hi).trans (le_add_of_nonneg_left hb.le))
    have size : B-(i.r-x) ≤ volume.real (tail (rest s i.r) i.r) :=
      sub_le_iff_le_add'.mpr (large.trans (useful h least))
    have next := ih _ (smaller hi) (fun j hj => hs j (Finset.mem_filter.mp hj).1)
      (fun _ hj => (Finset.mem_filter.mp hj).2) (sub_pos.mpr (lt_of_not_ge paid)) size
    refine prepend (hs _ hi) (le_max_left ..) (le_max_right ..) hx next ?_
    unfold len
    dsimp [x]
    linarith only [waste hi h later]

end Segment

#print axioms Segment.one
#print axioms Segment.prepend
#print axioms Segment.collect
end OrbArithmetic.Width.Intervals
