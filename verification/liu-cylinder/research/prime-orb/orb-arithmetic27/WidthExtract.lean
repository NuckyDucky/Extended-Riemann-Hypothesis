import WidthCollect

/-! ## Extract disjoint intervals at twice the target length -/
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

/-- Arbitrary overlap is allowed. The selected intervals have disjoint interiors
and their *original* lengths cost at most max(1,2B). -/
theorem extract {P : Segment → Prop} {B : ℝ} (s : Finset Segment)
    (hs : ∀ i ∈ s, P i) (hb : 0 < B) (large : B ≤ volume.real (whole s)) :
    ∃ c, Select P c B (max 1 (2*B)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hn : s.Nonempty := by
      by_contra! empty
      have zero : whole s = ∅ := by ext z; simp [mem,empty]
      rw [zero,measureReal_empty] at large
      exact hb.not_ge large
    obtain ⟨u,hu,hu'⟩ := s.exists_min_image Segment.l hn
    have eq : tail s u.l = whole s := by
      apply Set.inter_eq_left.mpr
      intro z hz
      obtain ⟨j,hj,h⟩ := (mem z).mp hz
      exact (hu' _ hj).trans h.1
    have clipped : B ≤ volume.real (tail s u.l) := by rwa [eq]
    obtain ⟨i,hi,least,_⟩ := chooseFirst hb clipped
    have left : u.l ≤ i.l := hu' i hi
    have hx := left.trans_lt i.lt
    by_cases h : B ≤ i.r-i.l
    · exact ⟨u.l,one (hs i hi) left le_rfl i.lt h (i.cap.trans (le_max_left ..))⟩
    have sub : ∀ j ∈ rest s i.r, P j := fun j hj => hs j (Finset.mem_filter.mp hj).1
    by_cases enough : B ≤ volume.real (whole (rest s i.r))
    · exact ih _ (smaller hi) sub enough
    have upper := clipped.trans (useful hx least)
    rw [max_eq_right left] at upper
    have picked := collect (P := P) (c := i.r) (B := B-(i.r-i.l))
      (rest s i.r) sub (fun _ hj => (Finset.mem_filter.mp hj).2)
      (sub_pos.mpr (lt_of_not_ge h)) (sub_le_iff_le_add'.mpr upper)
    refine ⟨u.l,prepend (hs _ hi) left le_rfl i.lt picked (le_trans ?_ (le_max_right ..))⟩
    unfold len
    linarith only [lt_of_not_ge enough]

end Segment

#print axioms Segment.extract
end OrbArithmetic.Width.Intervals
