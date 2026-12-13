import FarExact
import SharpAssembly
import SignedPrimePairBlockERH

/-!
# What the four routes share

The implications below return from the comparison theorem to the original
pair, one-sided, and square-block criteria. The three returned proofs reuse
the same field input. Their elementary receivers remain separate.
-/
namespace FieldTarget.PrimePairs.FourRoutes
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Filter Real
open MinimalCompositum PrimeHorn

/-- One width and one start work in all three original estimates. -/
def Together (a b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ l r : ℝ, 0 < l → l < r → r < 1 →
    ∃ δ ∈ Set.Ioo l r, ∀ t : ℝ, ∃ U ≥ t, 0 < U ∧
      farIntegral a ⌊exp (ε*U)⌋₊ U ((1+δ)*U) < (3/4)*exp (ε*U) ∧
      positiveAreaCellSum (score a) (1/2) U ((1+δ)*U) ≤ exp (ε*U) ∧
      positiveAreaCellSum b (1/2) U ((1+δ)*U) ≤ exp (ε*U)

theorem Together.far {a b : ℕ → ℝ} (h : Together a b) : FarBudget a := by
  intro ε he he'
  obtain ⟨δ,hd,hg⟩ := h ε he he' (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨δ,lt_trans (by norm_num) hd.1,fun t => ?_⟩
  obtain ⟨U,hU,_,hf,_⟩ := hg t
  exact ⟨U,hU,hf.le.trans (by linarith only [exp_pos (ε*U)])⟩

theorem together_of_sharp {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (h : SharpScore (weight K L)) : Together (weight K L) (blockScore K L) := by
  intro ε he he' l r hl hlr hr
  obtain ⟨δ,hd,hg⟩ := h.far_dense he he' hl hlr hr
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.same_width he he')
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hf⟩ := hg (max t R)
  exact ⟨U,(le_max_left _ _).trans hU,hu,hf,
    hR U ((le_max_right _ _).trans hU) δ (hl.trans hd.1) (hd.2.trans hr).le⟩

theorem rh_iff_far (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ FarBudget (weight (base L) L) :=
  ⟨fun h => ((SharpAssembly.rh_iff_sharp L).mp h).exactFar,
   fun h => field_of_pairs L (far_to_pairs (base L) L h)⟩

theorem rh_iff_together (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ Together (weight (base L) L) (blockScore (base L) L) :=
  ⟨fun h => together_of_sharp ((SharpAssembly.rh_iff_sharp L).mp h),
   fun h => (rh_iff_far L).mpr h.far⟩

theorem together (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    Together (weight (base L) L) (blockScore (base L) L) :=
  together_of_sharp (SharpAssembly.overfield L)

/-- No choice of a place or lift changes the late-window conclusion. -/
theorem cylinder (P : PlaceChoices) :
    Together (restrictedMark P) (blockScore CommutatorField Upper) := by
  intro ε he he' l r hl hlr hr
  obtain ⟨δ,hd,hg⟩ := together Upper ε he he' l r hl hlr hr
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hf,hs,hb⟩ := hg (max t (log 46))
  have h46 := (le_max_right _ _).trans hU
  refine ⟨U,(le_max_left _ _).trans hU,hu,?_,?_,hb⟩
  · rw [← restricted_far P _ h46]
    exact hf
  · rw [ChannelField.restricted_area P h46]
    exact hs

theorem tower_from_pairs (P : PlaceChoices) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  tower_and_sextic_of_restricted P (cylinder P).far

theorem via_pairs : _root_.ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_distant_pairs fun L _ _ _ _ _ => (together L).far

theorem via_blocks : _root_.ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_block_area fun L _ _ _ _ _ => (SharpAssembly.overfield L).blocks

theorem via_one_sided : _root_.ExtendedRiemannHypothesis.Statement :=
  GeneralReceiver.supplied_erh_of_nonsplit fun L _ _ _ _ _ =>
    (SharpAssembly.rh_iff_nonsplit L).mp (DerivedComparisonERH.field_rh L)

end FieldTarget.PrimePairs.FourRoutes
#print axioms FieldTarget.PrimePairs.FourRoutes.Together.far
#print axioms FieldTarget.PrimePairs.FourRoutes.together_of_sharp
#print axioms FieldTarget.PrimePairs.FourRoutes.rh_iff_far
#print axioms FieldTarget.PrimePairs.FourRoutes.rh_iff_together
#print axioms FieldTarget.PrimePairs.FourRoutes.together
#print axioms FieldTarget.PrimePairs.FourRoutes.cylinder
#print axioms FieldTarget.PrimePairs.FourRoutes.tower_from_pairs
#print axioms FieldTarget.PrimePairs.FourRoutes.via_pairs
#print axioms FieldTarget.PrimePairs.FourRoutes.via_blocks
#print axioms FieldTarget.PrimePairs.FourRoutes.via_one_sided
