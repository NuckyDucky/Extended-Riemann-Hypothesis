import Goals
import Disk

/-!
# The prime-power disk test for all Dirichlet characters

The primitive principal character contributes the pole-corrected zeta test.
The remaining tests use the von Mangoldt series twisted by each primitive
nonprincipal character. Reflection exchanges a character and its inverse.
-/

noncomputable section
open DirichletCharacter Filter Metric Topology
open scoped LSeries.notation
namespace GrandRH.Disk

variable {N : ℕ} [NeZero N]

/-- The logarithmic derivative after the change of variable. The twisted
von Mangoldt series equals the negative logarithmic derivative near 2. -/
def characterGerm (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (φ z) * deriv φ z

theorem characterGerm_eq (χ : DirichletCharacter ℂ N) :
    characterGerm χ =ᶠ[𝓝 0] fun z ↦ logDeriv (LFunction χ) (φ z) * deriv φ z := by
  have hφ : ContinuousAt (fun z ↦ (φ z).re) 0 :=
    (φ_analytic 0 (mem_ball_self zero_lt_one)).continuousAt.re
  filter_upwards [hφ (Ioi_mem_nhds (by norm_num : (1 : ℝ) < (φ 0).re))] with z h
  change 1 < (φ z).re at h
  rw [characterGerm, LSeries_twist_vonMangoldt_eq χ h, neg_div, neg_neg, logDeriv_apply,
    deriv_LFunction_eq_deriv_LSeries χ h, LFunction_eq_LSeries χ h]

theorem character_halfplane {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    Bounded (coeff (characterGerm χ)) ↔ ∀ s : ℂ, 1 / 2 < s.re → LFunction χ s ≠ 0 :=
  halfplane_test (fun s _ ↦ (differentiable_LFunction hχ).analyticAt s)
    (LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)) (characterGerm_eq χ)

theorem character_reflect {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive)
    {s : ℂ} (a : 0 < s.re) (b : s.re < 1) (z : LFunction χ s = 0) :
    LFunction χ⁻¹ (1 - s) = 0 := by
  have hs : s ≠ 0 := by rintro rfl; simp at a
  have ht : 1 - s ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at b
  have hg : gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with h | h <;> rw [h.gammaFactor_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos a
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hs), div_eq_zero_iff] at z
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl ht), hp.inv.completedLFunction_one_sub,
    inv_inv, z.resolve_right hg, mul_zero, zero_div]

theorem dirichlet_iff :
    DirichletRH ↔ Bounded (coeff primeGerm) ∧
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → χ ≠ 1 → Bounded (coeff (characterGerm χ)) := by
  constructor
  · intro H
    refine ⟨riemann_iff.mp H.riemann, ?_⟩
    intro N _ χ _ hχ
    apply (character_halfplane hχ).mpr
    intro s hs
    rcases lt_or_ge s.re 1 with h | h
    · exact fun z ↦ hs.ne' (H N χ s (by linarith) h z)
    · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  · rintro ⟨H, tests⟩
    apply dirichlet_iff_primitive.mpr
    intro N _ χ hp
    by_cases hχ : χ = 1
    · subst χ
      have hN : 1 = N := by rwa [IsPrimitive, conductor_one] at hp
      subst N
      rw [LFunction_modOne_eq]
      exact zeta_iff.mpr (riemann_iff.mpr H)
    intro s a b z
    rcases lt_trichotomy s.re (1 / 2) with lt | eq | gt
    · have hi : χ⁻¹ ≠ 1 := by simpa using hχ
      have h := (character_halfplane hi).mp (tests N χ⁻¹ hp.inv hi)
      exact (h (1 - s) (by simp; linarith) (character_reflect hp a b z)).elim
    · exact eq
    · exact ((character_halfplane hχ).mp (tests N χ hp hχ) s gt z).elim

#print axioms characterGerm_eq
#print axioms character_halfplane
#print axioms character_reflect
#print axioms dirichlet_iff
end GrandRH.Disk
