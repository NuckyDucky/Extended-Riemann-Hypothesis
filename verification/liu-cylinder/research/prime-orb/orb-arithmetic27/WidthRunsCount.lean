import WidthCoalesce
import WidthTiling
import Mathlib.Tactic.Choose

/-! ## Removing all unused cuts costs at most one piece per relevant index -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

/-- Move monotonically onto any nonempty finite set of indices.
Points already in the set stay put. -/
theorem retract (P : Finset ℕ) (hp : P.Nonempty) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ i, f i ∈ P) ∧ ∀ i ∈ P, f i = i := by
  let h := P.min' hp
  have hm := P.min'_mem hp
  let B (i : ℕ) := P.filter (· ≤ max h i)
  have e (i) : (B i).Nonempty := ⟨h,mem_filter.mpr ⟨hm,le_max_left ..⟩⟩
  let f (i : ℕ) := (B i).max' (e i)
  have least (i) : f i ∈ P ∧ f i ≤ max h i := mem_filter.mp ((B i).max'_mem (e i))
  refine ⟨f,?_,fun i => (least i).1,?_⟩
  · intro i j ij
    exact Finset.le_max' _ _ (mem_filter.mpr ⟨(least i).1,(least i).2.trans
      (max_le_max le_rfl ij)⟩ : f i ∈ B j)
  · intro i hi
    refine le_antisymm ((least i).2.trans (max_le (P.min'_le _ hi) le_rfl)) ?_
    exact Finset.le_max' _ _ (mem_filter.mpr ⟨hi,le_max_right ..⟩ : i ∈ B i)

lemma first_injective (M : Band) : Set.InjOn Prod.fst (M.intervals : Set (ℝ × ℝ)) := by
  intro i hi j hj eq
  by_contra ne
  rcases M.separated i hi j hj ne with a|b
  · exact (M.lt i hi).not_ge (a.trans_eq eq.symm)
  · exact (M.lt j hj).not_ge (b.trans_eq eq)

namespace Frame
variable {F : Frame} {a σ : ℕ → ℕ}

lemma earlier (mono : Monotone σ) {i j : ℕ} (hi : i ∈ F.indices) (hj : j ∈ F.indices)
    (lt : i < j) (equal : σ i = σ j)
    (first : Starts (F.band (a ∘ σ)) (F.cell j (a (σ j))).1) : False := by
  have prev : j-1 ∈ F.indices := mem_Ico.mpr
    ⟨le_trans (mem_Ico.mp hi).1 (by omega),lt_of_le_of_lt (Nat.sub_le ..) (mem_Ico.mp hj).2⟩
  have eq : σ (j-1) = σ j :=
    le_antisymm (mono (Nat.sub_le ..)) (equal.symm.trans_le (mono (by omega)))
  apply first.2 (F.cell (j-1) (a (σ (j-1))))
    (mem_image_of_mem (fun n => F.cell n (a (σ n))) prev)
  rw [eq,cell,cell]
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]

theorem piece_count (mono : Monotone σ) {P : Finset ℕ} (lands : ∀ i, σ i ∈ P)
    (M : Band) (keep : ∀ t ∈ M.intervals, Starts (F.band (a ∘ σ)) t.1) :
    M.card ≤ P.card := by
  have lift (t : ℝ × ℝ) (ht : t ∈ M.intervals) :
      ∃ i ∈ F.indices, (F.cell i (a (σ i))).1 = t.1 := by
    obtain ⟨p,hp,e⟩ := (keep t ht).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨i,hi,e⟩
  choose! f idx val using lift
  have root (t) (ht : t ∈ M.intervals) :
      Starts (F.band (a ∘ σ)) (F.cell (f t) (a (σ (f t)))).1 := by
    rw [val t ht]; exact keep t ht
  refine Finset.card_le_card_of_injOn (σ ∘ f) (fun t _ => lands _) ?_
  intro t ht u hu eq
  rcases lt_trichotomy (f t) (f u) with a'|e|a'
  · exact (earlier mono (idx t ht) (idx u hu) a' eq (root u hu)).elim
  · exact first_injective M ht hu ((val t ht).symm.trans
      ((congrArg (fun i => (F.cell i (a (σ i))).1) e).trans (val u hu)))
  · exact (earlier mono (idx u hu) (idx t ht) a' eq.symm (root t ht)).elim

end Frame

#print axioms retract
#print axioms Frame.piece_count
end OrbArithmetic.Sampling
