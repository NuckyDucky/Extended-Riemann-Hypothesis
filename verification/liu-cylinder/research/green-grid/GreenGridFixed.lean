import GreenGridTarget

/-! Audit of the quantifiers in the review's fractional criterion. -/
noncomputable section
namespace GreenGrid
open GreenMix GreenTower Real Filter ArtinPrimitiveRootsConjecture
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def FixedFraction (S : Finset (Over F)) (η : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, Fraction S η δ u

theorem late_fraction (h : DedekindZetaRH F) (S : Finset (Over F)) {D : ℝ} (hd : 0 < D) :
    ∀ᶠ u : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 → Fraction S η D u := by
  filter_upwards [below h hd] with u hu
  intro η hη hη' T hf hx
  have ht : 0 ≤ toll F u := div_nonneg
    (mul_nonneg (by norm_num) (GreenFixedMotion.rate_pos F).le) (exp_pos _).le
  have he := exp_pos (u/2)
  have hlt := mul_lt_mul_of_pos_left ((hu T hf).trans_le (sub_le_self _ ht)) hη
  exact False.elim (hx.not_ge (hlt.le.trans (mul_le_of_le_one_left he.le hη')))

theorem fixed_fraction_iff (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    FixedFraction S η ↔ DedekindZetaRH F := by
  constructor
  · intro p
    apply fraction_rh
    intro D hd
    refine ⟨insert (base F) S,Finset.insert_nonempty _ _,?_,η,hη,hη',?_⟩
    · intro E he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact relative_id F
      · exact hs E he
    · intro t
      obtain ⟨u,hu,δ,hδ,h⟩ := p D hd t
      refine ⟨u,hu,δ,hδ,fun T hf hx => ?_⟩
      obtain ⟨E,he,hg⟩ := h T hf hx
      exact ⟨E,Finset.mem_insert_of_mem he,hg⟩
  · intro h D hd t
    obtain ⟨u,hu,hp⟩ := ((eventually_ge_atTop t).and (late_fraction h S hd)).exists
    exact ⟨u,hu,D,le_rfl,hp η hη hη'⟩

theorem fix_in_advance (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ByWidth (Fraction (F := F)) ↔ FixedFraction S η :=
  fraction_iff.trans (fixed_fraction_iff S hs hη hη').symm

#print axioms late_fraction
#print axioms fixed_fraction_iff
#print axioms fix_in_advance
end GreenGrid
