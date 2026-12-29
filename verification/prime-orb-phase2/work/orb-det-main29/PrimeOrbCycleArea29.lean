import PrimeOrbChainArea29
import PrimeOrbCycle29
import PrimeOrbDual29

/-!
# Uniform bounds for a chosen pivot and for every pivot at once

A cyclic list gives a lower bound even if the omission may be chosen after
seeing the entire list. The mark separating the target has height one.
-/
noncomputable section
namespace PrimeOrb.Cycle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Determinant PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w C : ℕ}

theorem unit_separator (hw : 3 ≤ w) : Separates 0 (family w) := by
  let u : Label w := ⟨1, by have := Minor.card_le hw; omega⟩
  let q : Quad w := ((u,0),(u,0))
  have away (i : Fin (w+2)) : Chain.unitAt q (P hw i) = 0 := by
    have ne : P hw i ≠ q := fun h => (by decide : (0:ℕ) ≠ 1)
      (congrArg (fun x : Quad w => x.2.1.val) h)
    exact ite_eq_right ne
  refine ⟨Chain.unitAt q,fun x => ?_,fun i => ?_,?_⟩
  · unfold Chain.unitAt
    split <;> simp
  · change pairing (Chain.unitAt q) (read (family w i)) = 0
    rw [paired hw,away,away,mul_zero,sub_zero]
  · change pairing (Chain.unitAt q) target ≠ 0
    rw [Chain.eval]
    simp [target,q]

theorem exact_cost (hw : 3 ≤ w) (p : Fin (w+2)) (C : ℕ) :
    Oriented C (family w) p ↔ 2*w ≤ C := by
  have sep : Separates C (family w) := larger (unit_separator hw) (Nat.zero_le _)
  rw [at_height _ _ sep]
  change (∃ f, masks C (family w) p f ∧ pairing f (read (family w p)) ≠ 0) ↔ _
  rw [threshold hw p]
  have sub : w-1+1 = w := by omega
  have e : 2*(w-1)*(w+1) + 2 = 2*w*w := by
    generalize w-1 = j at sub ⊢
    rw [← sub]
    ring
  constructor
  · intro h
    by_contra no
    have u := Nat.mul_le_mul_right w (show C+1 ≤ 2*w by omega)
    rw [add_mul,one_mul] at u
    omega
  · intro h
    have u := Nat.mul_le_mul_right w h
    omega

theorem independent (hw : 3 ≤ w) : LinearIndependent ℚ (col (family w)) := by
  apply independent_of_marks
  intro p
  obtain ⟨f,hf,ne⟩ := visible_of_area _ _ ((exact_cost hw p (2*w)).mpr le_rfl)
  exact ⟨f,hf.2,ne⟩

theorem below (hw : 3 ≤ w) (h : C < 2*w) (p : Fin (w+2)) {f g : Quad w → ℤ}
    (hf : masks C (family w) p f) (hg : masks C (family w) p g) :
    area (family w p) f g = 0 ∧
    ∀ σ τ, exchange (scan (family w p) f σ) (scan (family w p) g τ) = 0 := by
  have miss : ¬ Visible C (family w) p :=
    fun v => h.not_ge ((exact_cost hw p C).mp ((at_height _ _
      (larger (unit_separator hw) (Nat.zero_le C))).mpr v))
  have a : pairing f (read (family w p)) = 0 := Classical.byContradiction fun ne => miss ⟨f,hf,ne⟩
  have b : pairing g (read (family w p)) = 0 := Classical.byContradiction fun ne => miss ⟨g,hg,ne⟩
  simp [integer,exchange_det,det,a,b]

theorem boundary (hw : 17 ≤ w) :
    (∀ i, Binary (family w i)) ∧ LinearIndependent ℚ (col (family w)) ∧
    Separates 0 (family w) ∧ ∀ p, Needed (family w) p ∧
    ¬ Oriented 33 (family w) p ∧ Oriented (2*w) (family w) p := by
  have h : 3 ≤ w := by omega
  refine ⟨legal h,independent h,unit_separator h,fun p => ?_⟩
  have yes := (exact_cost h p (2*w)).mpr le_rfl
  refine ⟨needed _ _ (visible_of_area _ _ yes),fun low => ?_,yes⟩
  have := (exact_cost h p 33).mp low
  omega

theorem all_pivots (hw : 3 ≤ w) (t : Fin (w+2) → Term w)
    (ht : ∀ i, Binary (t i)) (li : LinearIndependent ℚ (col t)) (p : Fin (w+2)) :
    Oriented (envelope w) t p := by
  apply (sharp hw t ht p).mpr
  have h : p ∉ Set.range p.succAbove := by
    rintro ⟨q,hq⟩
    exact Fin.succAbove_ne p q hq
  have no := li.notMem_span_image h
  rw [← Set.range_comp] at no
  exact no

def SomePivot (w C : ℕ) : Prop :=
  ∀ t : Fin (w+2) → Term w, (∀ i, Binary (t i)) → LinearIndependent ℚ (col t) →
    ∃ p, Oriented C t p

/-- Even when the pivot is free, the least universally sufficient C
is between 2w and max(33, 2w+3+ceil(log₂(w+2))). -/
theorem bracket (hw : 3 ≤ w) :
    (∀ C, SomePivot w C → 2*w ≤ C) ∧ SomePivot w (envelope w) := by
  constructor
  · intro c sufficesAt
    obtain ⟨p,hp⟩ := sufficesAt (family w) (legal hw) (independent hw)
    exact (exact_cost hw p c).mp hp
  · exact fun t ht li => ⟨0,all_pivots hw t ht li 0⟩

end PrimeOrb.Cycle
end
#print axioms PrimeOrb.Cycle.unit_separator
#print axioms PrimeOrb.Cycle.exact_cost
#print axioms PrimeOrb.Cycle.independent
#print axioms PrimeOrb.Cycle.below
#print axioms PrimeOrb.Cycle.boundary
#print axioms PrimeOrb.Cycle.all_pivots
#print axioms PrimeOrb.Cycle.bracket
