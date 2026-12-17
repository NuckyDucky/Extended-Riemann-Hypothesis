import CylinderRankChannels

/-! Return to the exact historical quantifiers. The selected primes
have been eliminated from the comparison itself. Changing from κ/2
to κ absorbs the single unit of approximation error, independently
of the number of cells and primes. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical

theorem unit_absorbed {κ U : ℝ} (hk : 0 < κ) (hu : 2/κ ≤ U) :
    Real.exp (κ/2*U) + 1 ≤ Real.exp (κ*U) := by
  have hh : 2 ≤ Real.exp (κ/2*U) := by
    have h := (div_le_iff₀ hk).mp hu
    linarith only [h,Real.add_one_le_exp (κ/2*U)]
  rw [show κ*U = κ/2*U + κ/2*U by ring,Real.exp_add]
  nlinarith only [hh]

variable (L : Type) [Field L] [NumberField L]

def TwoSums (t : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    ∀ S ⊆ cells U ((1+δ)*U),
      reference S U ((1+δ)*U) + channel L false t S U ((1+δ)*U) ≤
        Real.exp (κ*U) + channel L true t S U ((1+δ)*U)

theorem cofinal_iff_two_sums [IsGalois ℚ L] {t : ℕ} (ht : 0 < t) :
    Cofinal L ↔ TwoSums L t := by
  rw [cofinal_iff_singles]
  constructor
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h (κ/2) (by positivity) (by linarith)
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h (max U₀ (max 4 (2/κ)))
    obtain ⟨hu₀,hu₄,huκ⟩ := (show U₀ ≤ U ∧ 4 ≤ U ∧ 2/κ ≤ U by
      simpa only [max_le_iff] using hU)
    refine ⟨U,hu₀,hu,fun S hs => ?_⟩
    have ha : reference S U ((1+δ)*U) ≤ Real.exp (κ/2*U) + target L S U ((1+δ)*U) :=
      h S hs
    linarith only [ha,(comparison L ht hu₄ hs).2,unit_absorbed hκ huκ]
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h (max U₀ 4)
    obtain ⟨hu₀,hu₄⟩ := max_le_iff.mp hU
    refine ⟨U,hu₀,hu,fun S hs => ?_⟩
    change reference S U ((1+δ)*U) ≤ Real.exp (κ*U) + target L S U ((1+δ)*U)
    linarith only [h S hs,(comparison L ht hu₄ hs).1]

theorem all_iff_two_sums {t : ℕ} (ht : 0 < t) : AllWindows ↔
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      (∃ ζ : K, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] K) →
      TwoSums K t := by
  constructor <;> intro h K _ _ _ hζ ι
  · exact (cofinal_iff_two_sums K ht).mp (h K hζ ι)
  · exact (cofinal_iff_two_sums K ht).mpr (h K hζ ι)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms unit_absorbed
#print axioms cofinal_iff_two_sums
#print axioms all_iff_two_sums
