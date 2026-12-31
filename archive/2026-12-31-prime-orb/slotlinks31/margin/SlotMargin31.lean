import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Two positive readings on possibly different supports. The baseline is its actual
mass, so trimming the comparison region contributes the full unused allowance. -/
namespace PrimeOrb.SlotMargin31

variable {α β : Type*}

/-- A positive linear functional applied to a test in the indicated range. -/
theorem bounds (μ : (α → ℝ) →ₗ[ℝ] ℝ) (hμ : Monotone μ)
    (f : α → ℝ) {ε : ℝ} (hf : ∀ x, 1 - ε ≤ f x ∧ f x ≤ 1) :
    (1 - ε) * μ 1 ≤ μ f ∧ μ f ≤ μ 1 := by
  have h : (1 - ε) • (1 : α → ℝ) ≤ f := by
    intro x
    simpa using (hf x).1
  have hl := hμ h
  rw [map_smul, smul_eq_mul] at hl
  exact ⟨hl, hμ (fun x => (hf x).2)⟩

/-- Two-sided comparison for the signed reading, without any sign condition on it. -/
theorem centered (μ : (α → ℝ) →ₗ[ℝ] ℝ) (ν : (β → ℝ) →ₗ[ℝ] ℝ)
    (hμ : Monotone μ) (hν : Monotone ν)
    (f : α → ℝ) (g : β → ℝ) {ε : ℝ}
    (hf : ∀ x, 1 - ε ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 1 - ε ≤ g x ∧ g x ≤ 1) :
    (1 - ε) * μ 1 - ν 1 ≤ μ f - ν g ∧
      μ f - ν g ≤ μ 1 - (1 - ε) * ν 1 := by
  obtain ⟨a,b⟩ := bounds μ hμ f hf
  obtain ⟨c,d⟩ := bounds ν hν g hg
  exact ⟨sub_le_sub a d, sub_le_sub b c⟩

/-- The slack is measured before dividing by the positive factor 1-ε.
The condition allows a contribution from Q-D, even when η*h alone is too small. -/
theorem margin {M D Q h ε η S : ℝ} (he : ε < 1)
    (hlo : (1 - ε) * M - D ≤ S) (hs : S ≤ (1 - η) * h)
    (hbudget : ε * (Q + h) < η * h + (Q - D)) :
    0 < η * h + (Q - D) - ε * (Q + h) ∧
    η * h + (Q - D) - ε * (Q + h) ≤ (1 - ε) * (Q + h - M) ∧ M < Q + h := by
  have hp := sub_pos.mpr hbudget
  have hl : η * h + (Q - D) - ε * (Q + h) ≤ (1 - ε) * (Q + h - M) := by
    linarith only [hlo, hs]
  refine ⟨hp, hl, ?_⟩
  by_contra! hbad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.le)
    (sub_nonpos.mpr hbad))) (hp.trans_le hl)

/-- Full transfer with the simpler budget independent of the actual mass ν 1.
It retains the baseline improvement Q-ν 1 in the quantitative conclusion. -/
theorem transfer (μ : (α → ℝ) →ₗ[ℝ] ℝ) (ν : (β → ℝ) →ₗ[ℝ] ℝ)
    (hμ : Monotone μ) (hν : Monotone ν)
    (f : α → ℝ) (g : β → ℝ) {ε Q h η : ℝ} (he : ε < 1)
    (hf : ∀ x, 1 - ε ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 1 - ε ≤ g x ∧ g x ≤ 1)
    (hD : ν 1 ≤ Q) (hs : μ f - ν g ≤ (1 - η) * h)
    (hbudget : ε * (Q + h) < η * h) :
    ((1 - ε) * μ 1 - ν 1 ≤ μ f - ν g ∧ μ f - ν g ≤ μ 1 - (1 - ε) * ν 1) ∧
    0 < η * h + (Q - ν 1) - ε * (Q + h) ∧
    η * h + (Q - ν 1) - ε * (Q + h) ≤ (1 - ε) * (Q + h - μ 1) ∧ μ 1 < Q + h := by
  have hc := centered μ ν hμ hν f g hf hg
  exact ⟨hc, margin he hc.1 hs (hbudget.trans_le (le_add_of_nonneg_right (sub_nonneg.mpr hD)))⟩

#print axioms bounds
#print axioms centered
#print axioms margin
#print axioms transfer

end PrimeOrb.SlotMargin31
