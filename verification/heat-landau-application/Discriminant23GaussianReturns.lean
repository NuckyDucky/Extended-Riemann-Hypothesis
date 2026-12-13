import Discriminant23Gaussian
import Discriminant23WeightedReturns

namespace FieldTarget
open Complex ERH.ExternalResearch IsDedekindDomain NumberField ClassFieldTheory
open scoped NumberField BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- The weight used in the finite return-block theorem is literally the
even Gaussian atom in the full field Mellin reading. -/
theorem actual_gaussian_atom_eq (p : ℕ) (k : ℕ) (t : ℝ) :
    gaussianMonomial (0:Fin 2) (((p^k:ℕ):ℝ)*t) =
      primeGaussianWeight (p:ℝ) t k := by
  simp [gaussianMonomial,primeGaussianWeight]

theorem actual_heat_atom_eq (p : ℕ) (k : ℕ) (t : ℝ) :
    CylinderSmoothing.heatShell (p^k) t = primeHeatWeight (p:ℝ) t k := by
  unfold CylinderSmoothing.heatShell primeHeatWeight primeExpWeight
  simp only [Nat.cast_pow]
  rw [show 2*(p:ℝ)^k*t = (p:ℝ)^k*(2*t) by ring]

/-- A joint exact finite signed Gaussian block estimate, using the
same full coefficient family that enters the Gaussian Landau receiver. -/
theorem actual_gaussian_threeCycle_atoms
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal)
    (hd : q.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (hc : orderOf (ClassGroup.mk (discriminant23QuadraticSubfield : Type)
            (finitePrimeFractionalIdeal q)) = 3)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    let w := primeGaussianWeight (p.asIdeal.absNorm:ℝ) t
    let S := ∑ k ∈ Finset.range (3*N),
      fullHeatCoeff (p.asIdeal.absNorm^(k+1)) *
        gaussianMonomial (0:Fin 2) (((p.asIdeal.absNorm^(k+1):ℕ):ℝ)*t)
    0 ≤ S ∧ S ≤ Real.log p.asIdeal.absNorm*(2*(w 1-w (3*N+1))) := by
  simpa only [actual_gaussian_atom_eq] using
    actual_threeCycle_gaussian_bounds p hp q P hq hP σ hσ hd hc ht N

end
end FieldTarget

#print axioms FieldTarget.actual_gaussian_atom_eq
#print axioms FieldTarget.actual_heat_atom_eq
#print axioms FieldTarget.actual_gaussian_threeCycle_atoms
#print axioms FieldTarget.fullGaussian_poleData
#print axioms FieldTarget.classFold_ne_zero_of_fullGaussianArea
