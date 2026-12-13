import DedekindMixedThetaTail

/-! # Positivity of the mixed-theta remainder

The lattice and angular arguments follow the local DedekindMixedThetaClassMass
proof. Here we need only positivity of the integrand, before taking its Mellin
transform. The zero lattice vector supplies the subtracted constant.
-/

namespace FieldTarget.FixedDottieMesh

open Classical Complex MeasureTheory Set NumberField
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.AbelianQuotient
open scoped nonZeroDivisors

noncomputable section

private theorem theta_alpha_pos (K : Type) [Field K] [NumberField K] :
    0 < Theta.alpha K := by
  unfold Theta.alpha
  exact div_pos (mul_pos (by positivity) (regulator_pos K))
    (by exact_mod_cast torsionOrder_pos K)

private theorem radial_remainder_nonneg_real (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (u : Theta.Angular K) :
    ∃ b : ℝ, 0 ≤ b ∧ Theta.mixedRadialTheta K I t u - 1 = (b : ℂ) := by
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let N := Theta.shapeIdealLattice K I (Theta.mixedThetaShape K I t u)
    (fun v => ne_of_gt (expMapBasis_pos _ v))
  let g (x : N) := Real.exp (-Real.pi * ‖(x : E)‖^2)
  have hs : Summable g := by
    simpa only [g, Function.comp_def, Theta.norm_latticeGaussian] using
      (Theta.summable_latticeGaussian N Real.pi_pos).norm
  have h0 : g (0 : N) = 1 := by simp [g]
  have hb : 1 ≤ ∑' x : N, g x := by
    rw [← h0]
    exact hs.le_tsum _ (fun x _ => (Real.exp_pos _).le)
  refine ⟨(∑' x : N, g x) - 1, sub_nonneg.mpr hb, ?_⟩
  change (∑' x : N, Theta.latticeGaussian Real.pi (x : E)) - 1 = _
  have hg (x : N) : Theta.latticeGaussian Real.pi (x : E) = (g x : ℂ) := by
    simp [Theta.latticeGaussian, g]
  simp_rw [hg]
  rw [← Complex.ofReal_tsum, Complex.ofReal_sub, Complex.ofReal_one]

/-- Remove the zero lattice element in the ideal class used by the mixed theta pair. -/
private def mixedThetaClassRemainder (K : Type) [Field K] [NumberField K]
    (c : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  Theta.mixedAngularAverage K
    (FractionalIdeal.mk0 K (Theta.inverseClassIdealRepresentative K c)) t - 1

private theorem mixedThetaClassRemainder_eq_norm (K : Type) [Field K] [NumberField K]
    (c : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    mixedThetaClassRemainder K c t = (‖mixedThetaClassRemainder K c t‖ : ℂ) := by
  let I := FractionalIdeal.mk0 K (Theta.inverseClassIdealRepresentative K c)
  let q (u : Theta.Angular K) := Theta.mixedRadialTheta K I t u - 1
  have hvalue (u : Theta.Angular K) : q u = ((q u).re : ℂ) := by
    obtain ⟨b, _, hb⟩ := radial_remainder_nonneg_real K I t u
    have hq : q u = (b : ℂ) := hb
    rw [hq, Complex.ofReal_re]
  have hpos (u : Theta.Angular K) : 0 ≤ (q u).re := by
    obtain ⟨b, h, hb⟩ := radial_remainder_nonneg_real K I t u
    simpa [q, hb] using h
  let value := ∫ u in Theta.angularCube K, (q u).re
  have hv : 0 ≤ value := integral_nonneg hpos
  have he : mixedThetaClassRemainder K c t = (value : ℂ) := by
    change Theta.mixedAngularAverage K I t - 1 = (value : ℂ)
    rw [Theta.mixedAngularAverage_sub_one K I t ht]
    exact (congrArg (fun F : Theta.Angular K → ℂ => ∫ u in Theta.angularCube K, F u)
      (funext hvalue)).trans integral_ofReal
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]

theorem theta_remainder_eq_norm (K : Type) [Field K] [NumberField K]
    {t : ℝ} (ht : 0 < t) :
    (Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀ =
      (‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖ : ℂ) := by
  have hsum : (∑ c : ClassGroup (𝓞 K), mixedThetaClassRemainder K c t) =
      ((∑ c : ClassGroup (𝓞 K), ‖mixedThetaClassRemainder K c t‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => mixedThetaClassRemainder_eq_norm K c ht
  have he :
      (Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀ =
        (Theta.alpha K : ℂ) * ∑ c : ClassGroup (𝓞 K), mixedThetaClassRemainder K c t := by
    simp [Theta.mixedThetaPair, mixedThetaClassRemainder, Finset.sum_sub_distrib, mul_sub]
  have hs : 0 ≤ Theta.alpha K * ∑ c : ClassGroup (𝓞 K), ‖mixedThetaClassRemainder K c t‖ :=
    mul_nonneg (theta_alpha_pos K).le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [he, hsum, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hs]

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.theta_remainder_eq_norm
