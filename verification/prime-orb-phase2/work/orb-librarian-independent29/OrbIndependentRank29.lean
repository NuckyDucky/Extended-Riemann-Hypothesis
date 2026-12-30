import OrbIndependent29
import PrimeOrbTriangleRank29

noncomputable section
namespace PrimeOrb.Assist.Independent

open FieldTarget.CylinderTest PrimeOrb.PrivateTest PrimeOrb.Rectangle
open scoped Classical
variable {w r : ℕ}

/-- The off-diagonal rows alone already have full column dimension. -/
theorem off_dimension (hw : 0 < w) (hr : r ≤ w + 2^w) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (col w r))) = r := by
  rw [finrank_span_eq_card (independent hw hr), Fintype.card_fin]

/-- Restriction of a rational reading to the off-diagonal rows. -/
def restrictOff (w : ℕ) : (Quad w → ℚ) →ₗ[ℚ] (Off w → ℚ) where
  toFun f z := f z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem full_independent (hw : 0 < w) (hr : r ≤ w + 2^w) :
    LinearIndependent ℚ (PrimeOrb.Triangle.col (family w r)) :=
  LinearIndependent.of_comp (restrictOff w) (independent hw hr)

/-- The near-width filter retains every column, for every denominator. -/
theorem light_empty (w r D : ℕ) : (near D (family w r))ᶜ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  apply (Finset.mem_compl.mp hj)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [saturated]
  exact (Nat.le_add_right w (w/D)).trans (Nat.le_add_right _ 4)

theorem residual_eq (hw : 0 < w) (hr : r ≤ w + 2^w) (D : ℕ) :
    PrimeOrb.Triangle.residual (family w r) (near D (family w r))ᶜ = r := by
  rw [light_empty]
  have zero : PrimeOrb.Triangle.lightSpace (family w r) ∅ = ⊥ := by
    unfold PrimeOrb.Triangle.lightSpace
    apply Submodule.span_eq_bot.mpr
    rintro _ ⟨j, rfl⟩
    exact False.elim (Finset.notMem_empty j.val j.property)
  have li := (full_independent hw hr).map'
    (PrimeOrb.Triangle.lightSpace (family w r) ∅).mkQ (by rw [Submodule.ker_mkQ, zero])
  unfold PrimeOrb.Triangle.residual
  rw [finrank_span_eq_card li, Fintype.card_fin]

/-- A full-size list meets both residual tests while admitting a unit-height
separator. The equivalences for the filters impose their own height and width
thresholds. This example concerns the predicates on a single list. -/
theorem retained (hw : 0 < w) (D : ℕ) (large : w + 2 ≤ 2^(w/D)) :
    let t := family w (2^(w/D))
    (∀ j, FieldTarget.AxisTables.Binary (t j)) ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range (col w (2^(w/D))))) = 2^(w/D) ∧
    (near D t)ᶜ = ∅ ∧
    PrimeOrb.Triangle.residual t (near D t)ᶜ = 2^(w/D) ∧
    w + 2 ≤ PrimeOrb.Triangle.residual t (near D t)ᶜ ∧
    (∀ j, privateRows t j = ∅ ∧ modulus t j = 0 ∧ weight t j = 1) ∧
    ¬ Room t ∧ Separates 0 t := by
  have hr : w < 2^(w/D) := by omega
  have hu : 2^(w/D) ≤ w + 2^w :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self w D)).trans
      (Nat.le_add_left _ _)
  have he := residual_eq hw hu D
  exact ⟨binary w _, off_dimension hw hu, light_empty w _ D, he, large.trans he.ge,
    fun j => ⟨no_private hw hr j, modulus_zero hw hr j, weight_one hw hr j⟩,
    no_room hw hr, separates _ hw⟩

theorem max_size (hw : 2 ≤ w) :
    let t := family w (2^w)
    Module.finrank ℚ (Submodule.span ℚ (Set.range (col w (2^w)))) = 2^w ∧
    PrimeOrb.Triangle.residual t (near 1 t)ᶜ = 2^w ∧
    w + 2 ≤ PrimeOrb.Triangle.residual t (near 1 t)ᶜ ∧
    ¬ Room t ∧ Separates 0 t := by
  have large : w + 2 ≤ 2^w := by
    induction w, hw using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hp : 0 < w := by omega
  have hu : 2^w ≤ w + 2^w := Nat.le_add_left _ _
  have he := residual_eq hp hu 1
  exact ⟨off_dimension hp hu, he, large.trans he.ge,
    no_room hp (by omega), separates _ hp⟩

#print axioms off_dimension
#print axioms full_independent
#print axioms light_empty
#print axioms residual_eq
#print axioms retained
#print axioms max_size
end PrimeOrb.Assist.Independent

