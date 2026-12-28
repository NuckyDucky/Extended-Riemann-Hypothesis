import WidthIntervals

/-! ## Separate the covered length from the loss at a cut -/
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

/-- A short closed interval. The number 1 sets the unit of log-length. -/
structure Segment where
  l : ℝ
  r : ℝ
  lt : l < r
  cap : r-l ≤ 1

namespace Segment

def len (u : Segment) := u.r-u.l
def whole (s : Finset Segment) : Set ℝ := ⋃ i ∈ s, Set.Icc i.l i.r
def tail (s : Finset Segment) (c : ℝ) := whole s ∩ Set.Ici c
def rest (s : Finset Segment) (y : ℝ) := s.filter (fun i => y < i.r)

variable {s : Finset Segment} {c y t : ℝ} {i : Segment}

lemma mem (x : ℝ) : x ∈ whole s ↔ ∃ i ∈ s, i.l ≤ x ∧ x ≤ i.r := by
  simp only [whole,Set.mem_iUnion,exists_prop,Set.mem_Icc]

lemma compact (s : Finset Segment) : IsCompact (whole s) :=
  s.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

lemma finite (s : Finset Segment) : volume (whole s) ≠ ⊤ :=
  (compact s).measure_lt_top.ne

lemma slice (s : Finset Segment) (c : ℝ) : volume (tail s c) ≠ ⊤ :=
  ((compact s).inter_right isClosed_Ici).measure_lt_top.ne

lemma before (hi : i ∈ s) : i.len ≤ volume.real (whole s) := by
  rw [len,← volume_real_Icc_of_le i.lt.le]
  exact measureReal_mono (fun x hx => (mem x).mpr ⟨i,hi,hx⟩) (finite _)

/-- Pick the leftmost available point and reach as far to the right as possible. -/
theorem chooseFirst (ht : 0 < t) (large : t ≤ volume.real (tail s c)) :
    ∃ i ∈ s, (∀ j ∈ s, max c i.l ≤ max c j.l) ∧
      ∀ j ∈ rest s i.r, max c i.l < j.l := by
  have hn : s.Nonempty := by
    by_contra! empty
    have zero : tail s c = ∅ := by ext z; simp [tail,mem,empty]
    rw [zero,measureReal_empty] at large
    exact ht.not_ge large
  obtain ⟨u,hu,minimal⟩ := s.exists_min_image (fun i => max c i.l) hn
  let F := s.filter (fun i => max c i.l = max c u.l)
  obtain ⟨i,hi,better⟩ := F.exists_max_image Segment.r
    ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hi',same⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hi',fun j hj => same.trans_le (minimal j hj),?_⟩
  intro j hj
  obtain ⟨hj',longer⟩ := Finset.mem_filter.mp hj
  by_contra! h
  have eq := (max_le (le_max_left c i.l) h).trans_eq same
  exact longer.not_ge (better j (Finset.mem_filter.mpr ⟨hj',le_antisymm eq (minimal j hj')⟩))

lemma useful (hc : c < i.r) (least : ∀ j ∈ s, max c i.l ≤ max c j.l) :
    volume.real (tail s c) ≤ (i.r - max c i.l) + volume.real (tail (rest s i.r) i.r) := by
  let U := Set.Icc (max c i.l) i.r
  let V := tail (rest s i.r) i.r
  have sub : tail s c ⊆ U ∪ V := by
    rintro x ⟨hx,lower⟩
    obtain ⟨j,hj,hxj,xj⟩ := (mem x).mp hx
    rcases le_or_gt x i.r with e|e
    · exact Or.inl ⟨(least j hj).trans (max_le lower hxj),e⟩
    exact Or.inr ⟨(mem x).mpr ⟨j,Finset.mem_filter.mpr ⟨hj,e.trans_le xj⟩,hxj,xj⟩,e.le⟩
  have fin : volume (U ∪ V) ≠ ⊤ :=
    (measure_union_lt_top (s := U) (t := V) isCompact_Icc.measure_lt_top
      (lt_top_iff_ne_top.mpr (slice _ _))).ne
  have m := (measureReal_mono sub fin).trans (measureReal_union_le U V)
  rwa [show volume.real U = i.r - max c i.l from
    volume_real_Icc_of_le (max_le hc.le i.lt.le)] at m

lemma waste (hi : i ∈ s) (hc : c < i.r) (later : ∀ j ∈ rest s i.r, max c i.l < j.l) :
    max c i.l - i.l + volume.real (whole (rest s i.r)) ≤ volume.real (whole s) := by
  let U := Set.Ico i.l (max c i.l)
  let V := whole (rest s i.r)
  have sub : U ∪ V ⊆ whole s := by
    rintro x (hx|hx)
    · exact (mem x).mpr ⟨i,hi,hx.1,hx.2.le.trans (max_le hc.le i.lt.le)⟩
    obtain ⟨j,hj,h⟩ := (mem x).mp hx
    exact (mem x).mpr ⟨j,(Finset.mem_filter.mp hj).1,h⟩
  have apart : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,h⟩ := (mem x).mp hy
    exact hx.2.not_ge ((later j hj).le.trans h.1)
  have m := measureReal_mono sub (finite _)
  rw [measureReal_union apart (compact _).measurableSet
        (by unfold U; finiteness) (finite _),
      show volume.real U = max c i.l - i.l from volume_real_Ico_of_le (le_max_right _ _)] at m
  exact m

end Segment

#print axioms Segment.before
#print axioms Segment.chooseFirst
#print axioms Segment.useful
#print axioms Segment.waste
end OrbArithmetic.Width.Intervals
