import LiuPrimeRight
import LiuPaintDisk

/-! Transfer the cylinder test to the precise pole-removed statement.
The continuation is constructed from the same mixed-theta data.
The closed right boundary uses the elementary prime-ideal product. -/

noncomputable section
namespace FieldTarget.PaintBlock

open Complex Set Filter Topology NumberField ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.Hecke
open StripCover AreaReview.Scale MeasureTheory

variable (K : Type) [Field K] [NumberField K]

/-- Divide the reciprocal gamma factor at its zero before clearing the two poles.
This makes the field function entire, including at both endpoints. -/
theorem entire_solution :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, 1 < s.re → F s = (s - 1) * dedekindZeta K s := by
  obtain ⟨P,hk,hP⟩ := zeta_mixedThetaModel K
  obtain ⟨u,hu,hq⟩ := entire_division_at_zero (zetaGammaReciprocal K)
    (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  refine ⟨fun s => u s * poleCleared P s,hu.fun_mul (poleCleared_differentiable P hk),?_⟩
  intro s hs
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hm : P.Λ s = zetaGammaFactor K s * dedekindZeta K s :=
    (P.hasMellin (s := s) (by rwa [hk])).2.symm.trans (hP s hs).2
  change u s * poleCleared P s = _
  rw [poleCleared_eq P hk s h0 h1,hm]
  calc
    _ = ((s * u s) * zetaGammaFactor K s) * ((s - 1) * dedekindZeta K s) := by ring
    _ = _ := by rw [← hq,zetaGammaReciprocal_mul_factor K s hs,one_mul]

theorem remove_at_one {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * dedekindZeta K s) :
    IsDedekindZeta K (fun s => F s / (s - 1)) := by
  constructor
  · exact hf.differentiableOn.div
      (differentiable_id.sub_const 1).differentiableOn
      (fun _ hs => sub_ne_zero.mpr hs)
  · intro s hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    change F s / (s - 1) = _
    rw [hm s hs,mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1)]

theorem entire_iff_field :
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) * dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2)) ↔ DedekindZetaRH K := by
  constructor
  · rintro ⟨F,hf,hm,hz⟩
    rw [dedekindZetaRH_iff_strip (remove_at_one K hf hm)]
    intro s hs hu h
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hu
    exact hz s hs ((div_eq_zero_iff.mp h).resolve_right (sub_ne_zero.mpr h1))
  · intro h
    obtain ⟨F,hf,hm⟩ := entire_solution K
    refine ⟨F,hf,hm,?_⟩
    intro s hs hz
    rcases lt_or_ge s.re 1 with hu|hu
    · exact h _ (remove_at_one K hf hm) s hs hu (by rw [hz,zero_div])
    · exact (PrimeEdge.closed_right K hf hm hu hz).elim

/-- Nonnegative entries alone do not supply the comparison.
This example concerns arbitrary probes, without field hypotheses. -/
theorem positive_gap_failure :
    (∀ i, 0 ≤ positive 1 i) ∧ (∀ i, 0 ≤ positive (-1) i) ∧
    ¬ aligned (positive 1) (positive (-1)) := by
  refine ⟨positive_entries _, positive_entries _, ?_⟩
  rw [aligned_iff]
  have h := test (-1) 1 0 ‖(1:ℂ)‖ ‖(-1:ℂ)‖
  change ¬ independent (probe ‖(1:ℂ)‖ 1) (probe ‖(-1:ℂ)‖ (-1)) ≤
    matched (probe ‖(1:ℂ)‖ 1) (probe ‖(-1:ℂ)‖ (-1))
  norm_num at h ⊢
  linarith only [h]

/-- The reference order is fixed before looking at the readings. -/
def fixedOrder : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ rightBox n, ∃ᶠ j : ℕ in atTop,
    aligned (leftRow K j w) (rightRow K j w C)

/-- The single numerical choice q=1/4 is sufficient. -/
theorem fixed_order_iff_area :
    fixedOrder K ↔ ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
      ∃ᶠ j : ℕ in atTop,
        volume (misaligned K n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  refine (field_iff_aligned K).symm.trans ?_
  have he (C : ℝ) : Real.pi * ((1/4)/C)^2 = Real.pi/(16*C^2) := by ring
  simpa only [he] using field_iff_area_of_misalignment K (q := 1/4) (by norm_num) (by norm_num)

end FieldTarget.PaintBlock
end
