import Discriminant23PrimeArea
import DedekindCyclotomicRightInput
import DedekindDiscriminant23CharacterReflectedCounts
import DedekindDiscriminant23DirichletReduction

/-! The quadratic-base theorem together with the cofinal area condition
gives Dedekind RH for the actual sextic. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture

theorem discriminant23_dedekindRH_of_cofinal_prime_areas
    (hBase : DedekindZetaRH (discriminant23QuadraticSubfield : Type))
    (hArea : ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U)) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply (discriminant23_dedekindRH_iff_character hBase).mpr
  have hRight (w : ℂ) (hlo : 1 / 2 < w.re) (hhi : w.re < 1) :
      discriminant23CharacterFold w ≠ 0 := by
    let κ := (w.re - 1 / 2) / 2
    have hκ : 0 < κ := by dsimp [κ]; linarith
    have hκ₁ : κ < 1 / 2 := by dsimp [κ]; linarith
    obtain ⟨δ, hδ, h⟩ := hArea κ hκ hκ₁
    refine discriminant23_classFold_ne_zero_of_cofinal_prime_area hκ (by linarith) hδ h ?_
    dsimp [κ]
    linarith
  intro w h₀ h₁ hz
  rcases lt_trichotomy w.re (1 / 2 : ℝ) with h | h | h
  · have hre : (1 - w).re = 1 - w.re := by simp
    have hz' : discriminant23CharacterFold (1 - w) = 0 := by
      rw [discriminant23_characterFold_one_sub, hz]
    exact (hRight (1 - w) (by rw [hre]; linarith) (by rw [hre]; linarith) hz').elim
  · exact h
  · exact (hRight w h h₁ hz).elim

/-- At modulus 23 the one-sided Dirichlet statement supplies the quadratic
base of the sextic criterion. -/
theorem discriminant23_dedekindRH_of_dirichlet_right_and_cofinal_prime_areas
    (hD : ∀ (χ : DirichletCharacter ℂ 23) (w : ℂ),
      1 / 2 < w.re → (χ ≠ 1 ∨ w ≠ 1) → χ.LFunction w ≠ 0)
    (hArea : ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U)) :
    DedekindZetaRH Discriminant23GaloisField :=
  discriminant23_dedekindRH_of_cofinal_prime_areas
    (dedekindZetaRH_of_cyclotomic_embedding_of_dirichlet_right 23 _
      discriminant23_cyclotomicEmbedding hD) hArea

#check @discriminant23_dedekindRH_of_cofinal_prime_areas
#check @discriminant23_dedekindRH_of_dirichlet_right_and_cofinal_prime_areas
#print axioms discriminant23_dedekindRH_of_cofinal_prime_areas
#print axioms discriminant23_dedekindRH_of_dirichlet_right_and_cofinal_prime_areas

end FieldTarget
