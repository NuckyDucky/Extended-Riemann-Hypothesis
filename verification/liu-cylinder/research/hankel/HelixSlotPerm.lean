import HelixSlotSigns

/-! All coordinates, including the two hidden factors, have the same permutation symmetry. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {q : ℕ} {ps : List ℕ}

theorem slot_shuffle (σ : Equiv.Perm (Fin q)) :
    Set.BijOn (fun v => v ∘ σ) (assignments q m) (assignments q m) := by
  have hw : ∀ (e : Equiv.Perm (Fin q)) (v : Fin q → ℕ), weight (v ∘ e) = weight v :=
    fun e v => Equiv.prod_comp e v
  constructor
  · intro v hv
    exact (hw σ v).trans hv
  constructor
  · intro u _ v _ h
    funext i
    simpa using congrFun h (σ.symm i)
  · intro v hv
    refine ⟨v ∘ σ.symm,(hw σ.symm v).trans hv,?_⟩
    funext i
    simp

theorem slot_permute (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    (σ : Equiv.Perm (Fin (ps.length+2))) :
    Set.BijOn (fun v => slotGrid k m (v ∘ σ)) (assignments (ps.length+2) m)
      (pairedSet ps (3^k*m) (· ≠ 0)) :=
  (slot_bijection hi k hm h3).comp (slot_shuffle σ)

theorem slot_window (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m)
    (σ : Equiv.Perm (Fin (ps.length+2))) :
    let g := slotGrid k m (v ∘ σ)
    let a := 2 * ((3^k * v (σ 1) : ℕ) : ℤ)
    color g = a * chi (v (σ 0)) ∧ firstDiff g = a * chi m * chi (v (σ 1)) :=
  slot_signs hi k hm h3 ((slot_shuffle σ).mapsTo hv)

#print axioms slot_shuffle
#print axioms slot_permute
#print axioms slot_window
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
