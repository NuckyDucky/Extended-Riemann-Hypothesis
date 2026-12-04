import FieldTarget
import Statements

/-! On the stable pin, the compact proof and the field use the same Mathlib L-function.
The `Dirichlet435` names retain the historical bridge signature. -/

namespace Dirichlet435.DirichletCharacter

noncomputable abbrev LFunction {N : ℕ} [NeZero N]
    (χ : _root_.DirichletCharacter ℂ N) : ℂ → ℂ :=
  _root_.DirichletCharacter.LFunction χ

theorem differentiableAt_LFunction {N : ℕ} [NeZero N]
    (χ : _root_.DirichletCharacter ℂ N) (s : ℂ) (hs : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (LFunction χ) s :=
  _root_.DirichletCharacter.differentiableAt_LFunction χ s hs

theorem LFunction_eq_LSeries {N : ℕ} [NeZero N]
    (χ : _root_.DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = LSeries (χ ·) s :=
  _root_.DirichletCharacter.LFunction_eq_LSeries χ hs

end Dirichlet435.DirichletCharacter

namespace FieldTarget

open Complex Filter Set

theorem compactDirichlet_premise_eq :
    DirichletLZerosOnLine =
      (∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction) :=
  rfl

/-- The two continuations agree with the same Dirichlet series on `1 < re s`.
    Uniqueness of analytic continuation identifies them everywhere off `1`. -/
theorem compactLFunction_eq_field_off_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1) : Dirichlet435.DirichletCharacter.LFunction χ s = χ.LFunction s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have hne : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := Dirichlet435.DirichletCharacter.LFunction χ) (g := χ.LFunction) ?_ ?_ hpc hne ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    exact (Dirichlet435.DirichletCharacter.differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) ↦ ?_)
    · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)
    · exact (Dirichlet435.DirichletCharacter.LFunction_eq_LSeries χ hz).trans
        (DirichletCharacter.LFunction_eq_LSeries χ hz).symm

#check @compactDirichlet_premise_eq
#check @compactLFunction_eq_field_off_one
#print axioms compactDirichlet_premise_eq
#print axioms compactLFunction_eq_field_off_one

end FieldTarget
