module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

/-! ## Adding and transporting an anchored convex hull

The sets can be infinite or empty. An anchor may move under an affine
map. Keeping it in place is possible exactly when each of the old and
new anchors is covered. The sum identity records the two mixed terms
that disappear when a zero generator is already present on both sides.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Anchored
open scoped Pointwise
open Set

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
variable {a b : E} {s t : Set E}

def spanAt (a : E) (s : Set E) := convexHull ℝ (insert a s)

lemma center (a : E) (s : Set E) : a ∈ spanAt a s :=
  subset_convexHull ℝ _ (mem_insert _ _)

lemma contains (a : E) (s : Set E) : s ⊆ spanAt a s :=
  (subset_insert _ _).trans (subset_convexHull ℝ _)

lemma min (c : Convex ℝ t) (anchor : a ∈ t) (rest : s ⊆ t) : spanAt a s ⊆ t :=
  convexHull_min (insert_subset anchor rest) c

theorem move (f : E →ᵃ[ℝ] F) (a : E) (s : Set E) :
    f '' spanAt a s = spanAt (f a) (f '' s) := by
  rw [spanAt,spanAt,AffineMap.image_convexHull,image_insert_eq]

theorem change_anchor (a b : E) (s : Set E) :
    spanAt a s = spanAt b s ↔ a ∈ spanAt b s ∧ b ∈ spanAt a s := by
  constructor
  · intro e
    exact ⟨e ▸ center a s,e.symm ▸ center b s⟩
  · rintro ⟨ha,hb⟩
    exact Subset.antisymm (min (convex_convexHull _ _) ha (contains b s))
      (min (convex_convexHull _ _) hb (contains a s))

theorem affine_iff (f : E →ᵃ[ℝ] F) (a : E) (b : F) (s : Set E) :
    f '' spanAt a s = spanAt b (f '' s) ↔
      f a ∈ spanAt b (f '' s) ∧ b ∈ f '' spanAt a s := by
  rw [move,change_anchor]

theorem linear (f : E →ₗ[ℝ] F) (s : Set E) :
    f '' spanAt 0 s = spanAt 0 (f '' s) := by
  simpa using move f.toAffineMap 0 s

theorem omit_center (s : Set E) (a : E) :
    spanAt a s = convexHull ℝ s ↔ a ∈ convexHull ℝ s := by
  exact ⟨fun e => e ▸ center a s,
    fun ha => Subset.antisymm (min (convex_convexHull _ _) ha (subset_convexHull ℝ s))
      (convexHull_mono (subset_insert _ _))⟩

def mixed (a b : E) (s t : Set E) := ((fun x => x+b) '' s) ∪ ((fun y => a+y) '' t)

theorem both (a b : E) (s t : Set E) :
    spanAt a s + spanAt b t = spanAt (a+b) (mixed a b s t ∪ (s+t)) := by
  rw [spanAt,spanAt,← convexHull_add,spanAt]
  congr 1
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    rcases mem_insert_iff.mp hx with rfl|hx <;> rcases mem_insert_iff.mp hy with rfl|hy
    · exact mem_insert _ _
    · exact .inr (.inl (.inr ⟨_,hy,rfl⟩))
    · exact .inr (.inl (.inl ⟨_,hx,rfl⟩))
    · exact .inr (.inr ⟨_,hx,_,hy,rfl⟩)
  · rintro (rfl|((⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨x,hx,y,hy,rfl⟩))
    · exact ⟨a,mem_insert _ _,b,mem_insert _ _,rfl⟩
    · exact ⟨v,.inr hv,b,mem_insert _ _,rfl⟩
    · exact ⟨a,mem_insert _ _,v,.inr hv,rfl⟩
    · exact ⟨x,.inr hx,y,.inr hy,rfl⟩

theorem add_iff (a b : E) (s t : Set E) :
    spanAt (a+b) (s+t) = spanAt a s + spanAt b t ↔
      mixed a b s t ⊆ spanAt (a+b) (s+t) := by
  rw [both]
  constructor
  · intro e
    rw [e]
    exact subset_union_left.trans (contains _ _)
  · intro cover
    exact Subset.antisymm
      (min (convex_convexHull _ _) (center _ _) (subset_union_right.trans (contains _ _)))
      (min (convex_convexHull _ _) (center _ _) (union_subset cover (contains _ _)))

theorem zero_sum (s t : Set E) :
    spanAt 0 (s+t) = spanAt 0 s + spanAt 0 t ↔ s ∪ t ⊆ spanAt 0 (s+t) := by
  simpa [mixed] using add_iff (0:E) 0 s t

#print axioms affine_iff
#print axioms omit_center
#print axioms both
#print axioms add_iff
#print axioms zero_sum
end PrimeOrb.Anchored
