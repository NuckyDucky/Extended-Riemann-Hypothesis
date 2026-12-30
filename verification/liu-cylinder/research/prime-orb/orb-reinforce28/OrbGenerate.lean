module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base
public import OrbHull

/-! ## When a finite set of sites adds exactly

The four compatibility signatures come from OpenAI math
Price/Geometry/Generate, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The zero tests are sufficient conditions for two broader
equivalences. All real coefficients, including zero, are allowed.
-/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical
open PrimeOrb.Anchored (spanAt)

lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  apply le_antisymm
  · refine hull_le.mpr (fun x h => ?_)
    rcases Finset.mem_union.mp h with hs|ht
    · exact (show hull s ≤ hull s ⊔ hull t from le_sup_left) (mem_hull hs)
    · exact (show hull t ≤ hull s ⊔ hull t from le_sup_right) (mem_hull ht)
  · exact sup_le (hull_le.mpr (fun _ h => mem_hull (Finset.mem_union_left _ h)))
      (hull_le.mpr (fun _ h => mem_hull (Finset.mem_union_right _ h)))

theorem hull_linear (f : Plane →ₗ[ℝ] Plane) (s : Finset Plane) :
    (hull (s.image f) : Set Plane) = f '' (hull s : Set Plane) := by
  change spanAt 0 ((s.image f : Finset Plane) : Set Plane) = f '' spanAt 0 (s : Set Plane)
  rw [Finset.coe_image,PrimeOrb.Anchored.linear]

lemma hull_image_smul (r : ℝ) (s : Finset Plane) :
    hull (s.image (r • ·)) = r • hull s := by
  apply SetLike.ext'
  exact hull_linear (LinearMap.lsmul ℝ Plane r) s

theorem coe_iff (s : Finset Plane) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) ↔
    (0:Plane) ∈ convexHull ℝ (s : Set Plane) :=
  PrimeOrb.Anchored.omit_center _ _

lemma coe_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) :=
  (coe_iff s).mpr (subset_convexHull ℝ _ hs)

theorem hull_add_iff (s t : Finset Plane) :
    hull (s + t) = hull s + hull t ↔ hull s ⊔ hull t ≤ hull (s+t) := by
  rw [← hull_union,hull_le]
  have exactness : ((hull (s+t) : Cell) : Set Plane) = ((hull s + hull t : Cell) : Set Plane) ↔
      ((s ∪ t : Finset Plane) : Set Plane) ⊆ (hull (s+t) : Set Plane) := by
    change spanAt 0 ((s+t : Finset Plane) : Set Plane) =
        spanAt 0 (s : Set Plane) + spanAt 0 (t : Set Plane) ↔
      ((s ∪ t : Finset Plane) : Set Plane) ⊆ spanAt 0 ((s+t : Finset Plane) : Set Plane)
    rw [Finset.coe_add,Finset.coe_union,PrimeOrb.Anchored.zero_sum]
  exact ⟨fun h _ hx => exactness.mp (congrArg (fun C : Cell => (C : Set Plane)) h) hx,
    fun h => SetLike.ext' (exactness.mpr fun _ hx => h _ hx)⟩

lemma hull_add (s t : Finset Plane) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    hull (s + t) = hull s + hull t := by
  apply (hull_add_iff s t).mpr
  refine sup_le (hull_le.mpr ?_) (hull_le.mpr ?_)
  · intro u hu
    exact mem_hull (by simpa only [add_zero] using Finset.add_mem_add hu ht)
  · intro u hu
    exact mem_hull (by simpa only [zero_add] using Finset.add_mem_add hs hu)

#print axioms hull_union
#print axioms hull_linear
#print axioms hull_image_smul
#print axioms coe_hull_of_zero_mem
#print axioms hull_add_iff
#print axioms hull_add
end OAI.NumberTheory.ExtendedRiemannHypothesis.Cell
