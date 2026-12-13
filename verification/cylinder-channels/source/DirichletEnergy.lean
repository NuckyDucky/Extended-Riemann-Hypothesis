import MellinEnergy
import DirichletPath
import DirichletMajorant
import DirichletSharp
import ChannelField

namespace CylinderBand.Mellin

open AlpogeSuperZeta MeasureTheory Set
noncomputable section

/-- The rational Dirichlet result on the field pin, in the form used by the Mellin coefficients. -/
theorem dirichlet_zeros_on_line : DirichletLZerosOnLine :=
  FieldTarget.compactDirichlet_premise_eq ▸ FieldTarget.publishedDirichletOnFieldPin

/-- Every Dirichlet character has a finite horizon-independent damped prefix energy
above the critical half-plane boundary. The principal exponential term is removed in
the definition of `dirPath`. -/
theorem dirichlet_finite_energy {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1/2 < σ) (hσ₁ : σ ≤ 1) :
    ∃ C ≥ 0, ∀ b ≥ 0,
      (∫ u in Icc 0 b, Real.exp (-(2*σ)*u) * ‖dirPath χ u‖^2) ≤ C := by
  let a := ((1/2 : ℝ) + σ)/2
  have ha : 1/2 < a := by dsimp [a]; linarith
  have haσ : a < σ := by dsimp [a]; linarith
  obtain ⟨B, hB, hmaj⟩ := dirG_majorant dirichlet_zeros_on_line χ ha (haσ.le.trans hσ₁)
  refine ⟨∫ t : ℝ, (B t)^2, integral_nonneg (fun _ => sq_nonneg _), fun b hb => ?_⟩
  exact finite_energy (dirPath χ) (dirG χ) B (by linarith) haσ hσ₁
    (dirPath_measurable χ) (fun V _ => ⟨(V+1)*Real.exp V, fun _ hu => dirPath_norm_le_on_Icc χ hu⟩)
    (dirG_differentiable dirichlet_zeros_on_line χ ha) hB hmaj
    (fun z _ hz => dirPath_fourier_data χ hz) b hb

/-- The published rational Dirichlet result supplies the prime-only pointwise estimate
for every positive modulus, including the principal main term. -/
theorem dirichlet_prime_prefix_unconditional {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1/2 < σ) (hσ₁ : σ < 1) :
    ∃ C ≥ 0, ∀ x ≥ (2 : ℝ),
      ‖(∑ n ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime,
        χ (n : ZMod N) * (Real.log n : ℂ)) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ C*x^σ := by
  have h := dirichlet_prime_prefix_main_term dirichlet_zeros_on_line χ hσ hσ₁
  by_cases hχ : χ = 1
  · simpa only [ite_eq_left hχ] using h
  · simpa only [ite_eq_right hχ] using h

end

end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.dirichlet_zeros_on_line
#print axioms CylinderBand.Mellin.dirichlet_finite_energy
#print axioms CylinderBand.Mellin.dirichlet_prime_prefix_unconditional
