import FormalTargets.ExtendedRiemannHypothesis

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalTargetSeventhPass
open Filter Complex
open scoped Topology

/-- The actual analytic value of the entire pole-removed reading is fixed
by the one-sided residue limit of the exact Dedekind series. -/
theorem regularized_value_at_one (F : Type) [Field F] [NumberField F]
    (Z : ℂ → ℂ) (hZ : ContinuousAt Z 1)
    (hmatch : ∀ s : ℂ, 1 < s.re →
      Z s = (s - 1) * NumberField.dedekindZeta F s) :
    Z 1 = (NumberField.dedekindZeta_residue F : ℂ) := by
  have hlim : Tendsto (fun x : ℝ => Z (x : ℂ)) (𝓝[>] 1) (𝓝 (Z 1)) :=
    hZ.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hlim
  apply (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := hx
  rw [hmatch (x : ℂ) hx']
  push_cast
  <;> rfl

theorem regularized_one_ne_zero (F : Type) [Field F] [NumberField F]
    (Z : ℂ → ℂ) (hZ : ContinuousAt Z 1)
    (hmatch : ∀ s : ℂ, 1 < s.re →
      Z s = (s - 1) * NumberField.dedekindZeta F s) :
    Z 1 ≠ 0 := by
  rw [regularized_value_at_one F Z hZ hmatch]
  exact_mod_cast NumberField.dedekindZeta_residue_ne_zero F

/-- The pole point does not require a separate zero-free conjecture. -/
theorem regularized_closed_right_nonzero (F : Type) [Field F] [NumberField F]
    (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    (hmatch : ∀ s : ℂ, 1 < s.re →
      Z s = (s - 1) * NumberField.dedekindZeta F s)
    (hpunctured : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → Z s ≠ 0) :
    ∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0 := by
  intro s hs
  by_cases h : s = 1
  · subst s
    exact regularized_one_ne_zero F Z (hZ.continuous.continuousAt) hmatch
  · exact hpunctured s hs h

/-- Exact supplied target, with only the punctured right half-plane and
open-strip zero-location hypotheses. The value at the pole is discharged. -/
theorem supplied_erh_iff_punctured_data :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (F : Type) [Field F] [NumberField F],
        ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
          (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
          (∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) ∧
          (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → Z s ≠ 0) := by
  constructor
  · intro h F _ _
    obtain ⟨Z, hd, hm, hz⟩ := h F
    refine ⟨Z, hd, hm, (fun s h0 _ he => hz s h0 he), ?_⟩
    intro s hs _ he
    have h0 : 0 < s.re := by linarith
    have hline := hz s h0 he
    linarith
  · intro h F _ _
    obtain ⟨Z, hd, hm, hz, hr⟩ := h F
    refine ⟨Z, hd, hm, ?_⟩
    intro s hs he
    have hlt : s.re < 1 := lt_of_not_ge
      (fun hge => regularized_closed_right_nonzero F Z hd hm hr s hge he)
    exact hz s hs hlt he

#check @regularized_value_at_one
#check @regularized_one_ne_zero
#check @regularized_closed_right_nonzero
#check @supplied_erh_iff_punctured_data
#print axioms regularized_value_at_one
#print axioms regularized_one_ne_zero
#print axioms regularized_closed_right_nonzero
#print axioms supplied_erh_iff_punctured_data
end FormalTargetSeventhPass
