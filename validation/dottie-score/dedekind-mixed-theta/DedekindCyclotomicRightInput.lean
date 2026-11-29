import DedekindCyclotomicSubfields

/-! The one-sided rational Dirichlet statement suffices for the cyclotomic
field and its subfields. Reflection takes place on the Dedekind zeta of the
cyclotomic field. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField
open scoped ComplexConjugate

noncomputable section

local instance (m : ℕ) [NeZero m] : Fintype (DirichletCharacter ℂ m) := Fintype.ofFinite _

theorem cyclotomic_dedekindZetaRH_of_dirichlet_right (m : ℕ) [NeZero m]
    (hD : ∀ (χ : DirichletCharacter ℂ m) (w : ℂ),
      1 / 2 < w.re → (χ ≠ 1 ∨ w ≠ 1) → χ.LFunction w ≠ 0) :
    DedekindZetaRH (CyclotomicField m ℚ) := by
  let L := CyclotomicField m ℚ
  have hRight (w : ℂ) (hlo : 1 / 2 < w.re) (hhi : w.re < 1) :
      mixedThetaContinuation L w ≠ 0 := by
    intro hz
    have hw : w ≠ 1 := by
      rintro rfl
      norm_num at hhi
    have hProduct := cyclotomic_continuation_eq_dirichlet_product m
      (mixedThetaContinuation_isDedekind L) hw
    rw [hz, mul_zero] at hProduct
    obtain ⟨χ, _, hχ⟩ := Finset.prod_eq_zero_iff.mp hProduct.symm
    exact hD χ w hlo (Or.inr hw) hχ
  apply (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind L)).mpr
  intro w h₀ h₁ hz
  rcases lt_trichotomy w.re (1 / 2 : ℝ) with h | h | h
  · have hre : (1 - conj w).re = 1 - w.re := by simp
    exact (hRight (1 - conj w) (by rw [hre]; linarith) (by rw [hre]; linarith)
      (mixedThetaContinuation_reflects L w h₀ h₁ hz)).elim
  · exact h
  · exact (hRight w h h₁ hz).elim

theorem dedekindZetaRH_of_cyclotomic_embedding_of_dirichlet_right
    (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
    (ι : K →ₐ[ℚ] CyclotomicField m ℚ)
    (hD : ∀ (χ : DirichletCharacter ℂ m) (w : ℂ),
      1 / 2 < w.re → (χ ≠ 1 ∨ w ≠ 1) → χ.LFunction w ≠ 0) :
    DedekindZetaRH K := by
  let L := CyclotomicField m ℚ
  let F : IntermediateField ℚ L := ι.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofBijective ι.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective _⟩
  let _ : IsCyclotomicExtension {m} ℚ L := CyclotomicField.isCyclotomicExtension m ℚ
  let _ : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {m} ℚ L
  have hF := dedekindZetaRH_of_abelian_extension F L
    (cyclotomic_dedekindZetaRH_of_dirichlet_right m hD)
  intro Z hZ w hlo hhi hz
  exact hF Z ((isDedekindZeta_iff_of_ringEquiv e.toRingEquiv Z).mp hZ) w hlo hhi hz

#print axioms cyclotomic_dedekindZetaRH_of_dirichlet_right
#print axioms dedekindZetaRH_of_cyclotomic_embedding_of_dirichlet_right

end
end FieldTarget
