import FormalTargets.ExtendedRiemannHypothesis
import FieldTarget

set_option autoImplicit false

namespace FormalTargetResearch
open Complex ArtinPrimitiveRootsConjecture

/-- Assemble the exact supplied target from the existing strip-zero interface,
entire regularization, and a separate closed right-half-plane nonvanishing
hypothesis. The latter covers the pole point as well as the boundary. -/
theorem supplied_erh_of_field_data
    (h : ∀ (F : Type) [Field F] [NumberField F],
      ∃ P Z : ℂ → ℂ, IsDedekindZeta F P ∧ DedekindZetaRH F ∧
        Differentiable ℂ Z ∧
        (∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * P s) ∧
        (∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0)) :
    ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨P, Z, hP, hRH, hZ, hreg, hright⟩ := h F
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro s hs
    have hne : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [hreg s hne, hP.2 s hs]
  · intro s hs hz
    have hlt : s.re < 1 := lt_of_not_ge (fun hr => hright s hr hz)
    have hne : s ≠ 1 := by rintro rfl; norm_num at hlt
    have hprod : (s - 1) * P s = 0 := (hreg s hne).symm.trans hz
    exact hRH P hP s hs hlt ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))

/-- Reverse direction: a supplied regularized entire function gives a
punctured continuation by division. This proof is exploratory until checked. -/
theorem field_rh_of_supplied_erh (h : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  obtain ⟨Z, hZ, hmatch, hline⟩ := h F
  let P : ℂ → ℂ := fun s => Z s / (s - 1)
  have hP : IsDedekindZeta F P := by
    constructor
    · intro s hs
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
      exact (hZ s).differentiableWithinAt.div
        ((differentiable_id.sub_const (1 : ℂ)) s).differentiableWithinAt hne
    · intro s hs
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
      change Z s / (s - 1) = _
      rw [hmatch s hs, mul_comm]
      exact mul_div_cancel_right₀ _ hne
  rw [FieldTarget.dedekindZetaRH_iff_strip hP]
  intro s hs0 hs1 hz
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs1)
  apply hline s hs0
  change Z s / (s - 1) = 0 at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hne

#print axioms supplied_erh_of_field_data
#print axioms field_rh_of_supplied_erh
end FormalTargetResearch
