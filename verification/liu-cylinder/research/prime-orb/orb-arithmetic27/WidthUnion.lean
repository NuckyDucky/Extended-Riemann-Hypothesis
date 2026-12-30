import WidthExtract

/-! ## The same bound for the entire union, including all endpoints -/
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

def insides (P : Segment → Prop) : Set ℝ := ⋃ i : {i // P i}, Set.Ioo i.val.l i.val.r

def covered (P : Segment → Prop) : Set ℝ := {x | ∃ i, P i ∧ x ∈ Set.Icc i.l i.r}

lemma endpoints (P : Segment → Prop) : (covered P \ insides P).Countable := by
  let C := (insides P)ᶜ
  refine ((countable_setOfPred_isolated_right_within (s := C)).union
    (countable_setOfPred_isolated_left_within (s := C))).mono ?_
  rintro x ⟨⟨i,hi,hx⟩,out⟩
  have avoid {y : ℝ} (hy : y ∈ C) (h : y ∈ Set.Ioo i.l i.r) : False :=
    hy (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
  rcases lt_or_ge x i.r with hr|hr
  · refine Or.inl ⟨out, empty_mem_iff_bot.mp (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_,Iio_mem_nhds hr,?_⟩)⟩
    rintro y ⟨h,hy,e⟩
    exact (avoid hy ⟨hx.1.trans_lt e,h⟩).elim
  have hl := i.lt.trans_le hr
  refine Or.inr ⟨out, empty_mem_iff_bot.mp (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_,Ioi_mem_nhds hl,?_⟩)⟩
  rintro y ⟨h,hy,e⟩
  exact (avoid hy ⟨h,lt_of_lt_of_le e hx.2⟩).elim

theorem measurable (P : Segment → Prop) : MeasurableSet (covered P) := by
  have sub : insides P ⊆ covered P := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨_,i.property,Set.Ioo_subset_Icc_self hi⟩
  rw [← Set.union_sdiff_cancel sub]
  exact (isOpen_iUnion (fun _ => isOpen_Ioo)).measurableSet.union (endpoints P).measurableSet

/-- No restriction on the number, spacing or overlap of the input intervals. -/
theorem total (P : Segment → Prop) {B : ℝ} (hb : 0 < B)
    (reject : ∀ c, ¬ Select P c B (max 1 (2*B))) :
    volume (covered P) ≤ ENNReal.ofReal B := by
  have op : IsOpen (insides P) := isOpen_iUnion (fun _ => isOpen_Ioo)
  have sub : covered P ⊆ insides P ∪ (covered P \ insides P) := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩
  have h := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [(endpoints P).measure_zero volume,add_zero] at h
  refine h.trans ?_
  by_contra! big
  obtain ⟨K,hK,hc,hbK⟩ := op.exists_lt_isCompact big
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun i : {i // P i} => Set.Ioo i.val.l i.val.r) (fun _ => isOpen_Ioo) hK
  let t := s.image Subtype.val
  have ht : ∀ i ∈ t, P i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  have cover : K ⊆ whole t := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨his,xi⟩ := Set.mem_iUnion.mp hi
    exact (mem x).mpr ⟨i.val,Finset.mem_image_of_mem _ his,Set.Ioo_subset_Icc_self xi⟩
  have q := ENNReal.toReal_mono (finite t) (hbK.le.trans (measure_mono cover))
  rw [ENNReal.toReal_ofReal hb.le] at q
  obtain ⟨c,hit⟩ := extract t ht hb q
  exact reject c hit

end Segment

#print axioms Segment.endpoints
#print axioms Segment.measurable
#print axioms Segment.total
end OrbArithmetic.Width.Intervals
