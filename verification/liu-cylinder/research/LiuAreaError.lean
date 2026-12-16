import LiuAreaScale

/-! A rigorous bound on integrated squared error permits exceptional points.
All areas are input-plane areas, with no independence assumption. -/
noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set MeasureTheory Filter Topology ArtinPrimitiveRootsConjecture StripCover
open scoped ENNReal

def energy (F G : ℂ → ℂ) (B : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in B, ENNReal.ofReal (‖F z - G z‖^2)

theorem energy_transfer {F G : ℂ → ℂ} {B : Set ℂ} {t : ℝ}
    (hf : Measurable F) (hg : Measurable G) (ht : 0 < t) :
    ENNReal.ofReal (t^2) * volume (low F B t) ≤
    ENNReal.ofReal (t^2) * volume (hits G B (2*t)) + energy F G B := by
  let E := {z ∈ B | t ≤ ‖F z - G z‖}
  have he : ENNReal.ofReal (t^2) * volume E ≤ energy F G B := by
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono (g := fun z => ENNReal.ofReal (‖F z - G z‖^2))
      (by fun_prop) ?_) (lintegral_mono_set (show E ⊆ B from fun _ h => h.1))
    intro z hz
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hz.2 2)
  have hsub : low F B t ⊆ hits G B (2*t) ∪ E := by
    intro z hz
    by_cases h : t ≤ ‖F z - G z‖
    · exact Or.inr ⟨hz.1,h⟩
    apply Or.inl
    apply low_subset_hits
    have hsum := norm_add_le (G z - F z) (F z)
    rw [sub_add_cancel,norm_sub_rev] at hsum
    exact ⟨hz.1,by linarith [hz.2]⟩
  calc
    _ ≤ ENNReal.ofReal (t^2) * (volume (hits G B (2*t)) + volume E) :=
      mul_le_mul_right (le_trans (measure_mono hsub) (measure_union_le _ _)) _
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl he

/-- The error is an integral over the full box. A finite model G may be
different on every box. The two costs spend a single shared allowance. -/
def ApproxArea (F : ℂ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ G : ℂ → ℂ, Measurable G ∧
    ENNReal.ofReal (t^2) * volume (hits G (rightBox n) (2*t)) + energy F G (rightBox n)
      < ENNReal.ofReal (t^2) * ENNReal.ofReal (budget n t)

theorem field_of_approx (K : Type) [Field K] [NumberField K]
    (h : ApproxArea (mixedThetaEntireReading K)) : DedekindZetaRH K := by
  apply (field_iff_sparse K).mpr
  apply (sparse_iff (mixedThetaEntireReading_differentiable K).differentiableOn).mpr
  apply thin_of_one_scale
  intro N
  obtain ⟨n,hn,t,ht,h1,G,hG,harea⟩ := h N
  refine ⟨n,hn,t,ht,h1,?_⟩
  have hlt := (energy_transfer (mixedThetaEntireReading_differentiable K).continuous.measurable
    hG ht).trans_lt harea
  by_contra! hge
  exact hlt.not_ge (by gcongr)

end FieldTarget.AreaReview.Scale
end
#print axioms FieldTarget.AreaReview.Scale.energy_transfer
#print axioms FieldTarget.AreaReview.Scale.field_of_approx
