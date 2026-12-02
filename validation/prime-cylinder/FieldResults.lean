import DirectAbelianScope
import CylinderStabilizedAxis
import CylinderDyadicWindows
import CylinderPrimePairOverlap

/-! Field-side entry point for the discriminant −23 cylinder and its linked
rational Dirichlet input. Each printed type retains the arithmetic hypotheses
under which its conclusion was proved. -/
namespace FieldTarget.Results

open ArtinPrimitiveRootsConjecture PrimeHorn PrimeHorn.PrimePair

-- The linked rational Dirichlet proof and its abelian consequences.
export FieldTarget (publishedDirichletOnFieldPin linked_abelian_result linked_discriminant23_base)
#check @publishedDirichletOnFieldPin
#check @linked_abelian_result
#check @linked_discriminant23_base

-- Labels, quadratic splitting, and joined area over all occupied green ranks.
export FieldTarget.CylinderWindows (normal_reads_quadratic_splitting shell_from_normal_and_corner)
export PrimeHorn.AllRanks (area_eq_full_window)
export PrimeHorn.PrimePair (area_add_overlap_le strict_saving_47_59)
#check @normal_reads_quadratic_splitting
#check @shell_from_normal_and_corner
#check @area_eq_full_window
#check @area_add_overlap_le
#check @strict_saving_47_59

/-- A finite allocation may change from one window to the next. Its cost is
the smaller of the two gross prime volumes less the integrated overlap.
The width is chosen before the lower limit on the start of the window. -/
def CofinalPairBudget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ max t 0,
    ∃ N : ℕ, Real.exp ((1+δ)*U) < N ∧ ∃ A : Allocation N,
      min (gross N positiveWeight U ((1+δ)*U)) (gross N negativeWeight U ((1+δ)*U)) -
        overlap A U ((1+δ)*U) ≤ Real.exp (κ*U)

/-- Any finite log-weight pairing satisfying the cofinal budget suffices
for Dedekind RH of this sextic, using the linked Dirichlet proof. -/
theorem sexticRH_of_pair_budget (places : PlaceChoices) (h : CofinalPairBudget) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sexticRH_of_all_green_areas places
  intro κ hk hk'
  obtain ⟨δ,hδ,good⟩ := h κ hk hk'
  refine ⟨δ,hδ,?_⟩
  intro t
  obtain ⟨U,hU,N,hN,A,hA⟩ := good t
  have hu : 0 ≤ U := (le_max_right _ _).trans hU
  have hub : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hδ.le hu]
  exact ⟨U,(le_max_left _ _).trans hU,by linarith [area_add_overlap_le A places hu hub hN]⟩

-- The all-field statement asks for the cylinders of the indicated overfields.
export FieldTarget.CylinderWindows (sextic_dyadic_iff sexticRH_of_dyadic_cylinder
  allRH_of_field_dyadic_cylinders)
#check @sextic_dyadic_iff
#check @sexticRH_of_dyadic_cylinder
#check @allRH_of_field_dyadic_cylinders

#print axioms linked_abelian_result
#print axioms linked_discriminant23_base
#print axioms shell_from_normal_and_corner
#print axioms area_add_overlap_le
#print axioms strict_saving_47_59
#print axioms sexticRH_of_pair_budget
#print axioms allRH_of_field_dyadic_cylinders

end FieldTarget.Results
