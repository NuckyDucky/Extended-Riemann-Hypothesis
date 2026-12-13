import FrobeniusSmoothWeights
import Discriminant23HeatLandau

namespace FieldTarget

open IsDedekindDomain NumberField ClassFieldTheory ERH.ExternalResearch
open scoped NumberField BigOperators Classical

noncomputable section
set_option maxHeartbeats 4000000

variable (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal)

include hp hq hP hσ

/-- Actual rational prime-power coefficient, expressed in exactly the two
return masks of the separately verified finite-field orbit comparison. -/
theorem fullHeatCoeff_return_masks (k : ℕ) (hk : 0 < k) :
    fullHeatCoeff (p.asIdeal.absNorm^k) =
      -Real.log p.asIdeal.absNorm *
        (traceFromReturns (q.asIdeal.inertiaDeg (𝓞 ℚ))
          (orderOf (ClassGroup.mk (discriminant23QuadraticSubfield : Type)
            (finitePrimeFractionalIdeal q))) k : ℝ) := by
  rw [fullHeatCoeff_trace p hp q P hq hP σ hσ k hk,
    discriminant23_frobenius_trace_pow_eq p hp q P hq hP σ hσ k,traceFromReturns]

variable (hd : q.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (hc : orderOf (ClassGroup.mk (discriminant23QuadraticSubfield : Type)
            (finitePrimeFractionalIdeal q)) = 3)

include hd hc in
theorem fullHeatCoeff_threeCycle (k : ℕ) (hk : 0 < k) :
    fullHeatCoeff (p.asIdeal.absNorm^k) =
      -Real.log p.asIdeal.absNorm*(traceFromReturns 1 3 k:ℝ) := by
  rw [fullHeatCoeff_return_masks p hp q P hq hP σ hσ k hk,hd,hc]

include hd hc in
theorem actual_threeCycle_weighted_sum (w : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (3*N), fullHeatCoeff (p.asIdeal.absNorm^(k+1))*w (k+1)) =
      Real.log p.asIdeal.absNorm * signedReturnSum w N := by
  unfold signedReturnSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [fullHeatCoeff_threeCycle p hp q P hq hP σ hσ hd hc (k+1) (by omega)]
  ring

include hd hc in
theorem actual_threeCycle_gaussian_bounds {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    let w := primeGaussianWeight (p.asIdeal.absNorm:ℝ) t
    let S := ∑ k ∈ Finset.range (3*N), fullHeatCoeff (p.asIdeal.absNorm^(k+1))*w (k+1)
    0 ≤ S ∧ S ≤ Real.log p.asIdeal.absNorm * (2*(w 1-w (3*N+1))) := by
  dsimp only
  rw [actual_threeCycle_weighted_sum p hp q P hq hP σ hσ hd hc]
  have hprime := ratPrimeAbsNorm_prime p
  have hp1 : (1:ℝ) ≤ p.asIdeal.absNorm := by exact_mod_cast hprime.one_lt.le
  have hlog := Real.log_nonneg hp1
  obtain ⟨h0,h1⟩ := gaussian_threeCycle_bounds hp1 ht N
  exact ⟨mul_nonneg hlog h0,mul_le_mul_of_nonneg_left h1 hlog⟩

include hd hc in
theorem actual_threeCycle_heat_bounds {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    let v := primeExpWeight (p.asIdeal.absNorm:ℝ) t
    let w := primeExpWeight (p.asIdeal.absNorm:ℝ) (2*t)
    let S := (∑ k ∈ Finset.range (3*N), fullHeatCoeff (p.asIdeal.absNorm^(k+1))*
      primeHeatWeight (p.asIdeal.absNorm:ℝ) t (k+1));
    -(Real.log p.asIdeal.absNorm*(2*(w 1-w (3*N+1)))) ≤ S ∧
      S ≤ Real.log p.asIdeal.absNorm*(2*(v 1-v (3*N+1))) := by
  dsimp only
  rw [actual_threeCycle_weighted_sum p hp q P hq hP σ hσ hd hc]
  have hprime := ratPrimeAbsNorm_prime p
  have hp1 : (1:ℝ) ≤ p.asIdeal.absNorm := by exact_mod_cast hprime.one_lt.le
  have hlog := Real.log_nonneg hp1
  obtain ⟨h0,h1⟩ := heat_threeCycle_bounds hp1 ht N
  exact ⟨by simpa only [mul_neg] using mul_le_mul_of_nonneg_left h0 hlog,
    mul_le_mul_of_nonneg_left h1 hlog⟩

end
end FieldTarget

#print axioms FieldTarget.fullHeatCoeff_return_masks
#print axioms FieldTarget.fullHeatCoeff_threeCycle
#print axioms FieldTarget.actual_threeCycle_weighted_sum
#print axioms FieldTarget.actual_threeCycle_gaussian_bounds
#print axioms FieldTarget.actual_threeCycle_heat_bounds
