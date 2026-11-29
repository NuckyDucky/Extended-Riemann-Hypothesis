import DedekindDiscriminant23CompletedProduct
import DedekindFieldInputs
import Discriminant23RationalLogRegroup
import EulerFactorLogDerivative
import DedekindZetaZeroFree.Arithmetic.Ideals.Counting.NormSeries
import DedekindZetaZeroFree.LFunctions.Dedekind.ReciprocalGammaFactor

/-!
The logarithmic derivative of the actual discriminant `-23` class factor.
Both nontrivial class characters give the same continued function, so their
two ideal-prime expansions can be averaged before regrouping over rational primes.
-/

namespace FieldTarget

open IsDedekindDomain
open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "Prime23" => HeightOneSpectrum (𝓞 F23)
private def qNorm (q : Prime23) : ℕ := q.asIdeal.absNorm

/-- The entire class factor after removing the quadratic gamma factor. -/
def discriminant23ClassFactor (w : ℂ) : ℂ :=
  zetaGammaReciprocal F23 w * discriminant23CharacterFold w

theorem discriminant23_classFactor_entire : Differentiable ℂ discriminant23ClassFactor :=
  (zetaGammaReciprocal_differentiable F23).mul discriminant23CharacterFold_differentiable

theorem discriminant23_classFactor_zero_iff_fold {w : ℂ} (hw : 0 < w.re) :
    discriminant23ClassFactor w = 0 ↔ discriminant23CharacterFold w = 0 := by
  have hGamma : zetaGammaReciprocal F23 w ≠ 0 := by
    have h : zetaGammaReciprocal F23 w = (dedekindGammaFactor F23 w)⁻¹ := by
      simp only [zetaGammaReciprocal, dedekindGammaFactor, neg_div, Complex.cpow_neg,
        mul_inv, inv_pow]
    rw [h]
    exact inv_ne_zero (dedekindGammaFactor_ne_zero F23 hw)
  rw [discriminant23ClassFactor, mul_eq_zero]
  simp [hGamma]

theorem discriminant23_classFactor_eq_classSeries {k : ℕ} (hk : k = 1 ∨ k = 2)
    {w : ℂ} (hw : 1 < w.re) :
    discriminant23ClassFactor w = discriminant23ClassSeries k w := by
  rw [discriminant23ClassFactor, ← discriminant23_completed_character_eq_fold hk hw,
    ← mul_assoc, zetaGammaReciprocal_mul_factor F23 w hw, one_mul]

private theorem primeNorm_one_lt (q : Prime23) : 1 < q.asIdeal.absNorm := by
  refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨?_, ?_⟩
  · exact Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot
  · exact Ideal.absNorm_eq_one_iff.not.mpr q.isPrime.ne_top

private theorem primeNorm_summable (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun q : Prime23 => (q.asIdeal.absNorm : ℝ) ^ (-σ)) := by
  let f (q : Prime23) : DedekindZetaZeroFree.NonzeroIdeal F23 := ⟨q.asIdeal, q.ne_bot⟩
  have hf : Function.Injective f := fun _ _ h =>
    HeightOneSpectrum.asIdeal_injective
      (congrArg (fun I : DedekindZetaZeroFree.NonzeroIdeal F23 => I.val) h)
  change Summable
    ((fun I : DedekindZetaZeroFree.NonzeroIdeal F23 =>
      Real.rpow (DedekindZetaZeroFree.idealNorm I.val) (-σ)) ∘ f)
  exact (DedekindZetaZeroFree.ideal_norm_rpow_summable F23 σ hσ).comp_injective hf

/-- Either class character expands the logarithmic derivative of the same
continued function, in the half-plane of absolute convergence. -/
theorem discriminant23_classFactor_ne_zero_and_logDeriv_hasSum {k : ℕ} (hk : k = 1 ∨ k = 2)
    {w : ℂ} (hw : 1 < w.re) :
    discriminant23ClassFactor w ≠ 0 ∧
    HasSum
      (EulerFactorLogDerivative.powerTerm qNorm
        (fun q => discriminant23ClassWeight k q.asIdeal) w)
      (logDeriv discriminant23ClassFactor w) := by
  refine EulerFactorLogDerivative.ne_zero_and_hasSum_logDeriv qNorm _ primeNorm_one_lt
    (fun q => discriminant23ClassWeight_norm_le k q.asIdeal) primeNorm_summable _ ?_ hw
  intro z hz
  rw [discriminant23_classFactor_eq_classSeries hk hz]
  exact discriminant23ClassSeries_hasProd k hz

theorem discriminant23_classFactor_pairedLogDeriv_hasSum {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun qj : Prime23 × ℕ =>
      -(Real.log (qj.1.asIdeal.absNorm : ℝ) : ℂ) *
        discriminant23PairedClassLogWeight qj.1.asIdeal (qj.2 + 1) *
        ((qj.1.asIdeal.absNorm : ℂ) ^ (-w)) ^ (qj.2 + 1) / 2)
      (logDeriv discriminant23ClassFactor w) := by
  have h₁ :=
    (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum (Or.inl rfl : 1 = 1 ∨ 1 = 2) hw).2
  have h₂ :=
    (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum (Or.inr rfl : 2 = 1 ∨ 2 = 2) hw).2
  have h := (h₁.add h₂).div_const (2 : ℂ)
  rw [show (logDeriv discriminant23ClassFactor w + logDeriv discriminant23ClassFactor w) / 2 =
      logDeriv discriminant23ClassFactor w by ring] at h
  refine h.congr_fun fun qj => ?_
  simp only [EulerFactorLogDerivative.powerTerm, EulerFactorLogDerivative.term,
    discriminant23PairedClassLogWeight, qNorm, mul_pow]
  ring

/-- The actual class logarithmic derivative, indexed by rational integers. -/
theorem discriminant23_classFactor_rationalLogDeriv_hasSum {w : ℂ} (hw : 1 < w.re) :
    LSeriesHasSum discriminant23FullLogDerivCoeff w (logDeriv discriminant23ClassFactor w) :=
  discriminant23_idealLogDeriv_hasSum_rational
    (discriminant23_classFactor_pairedLogDeriv_hasSum hw)

#print axioms discriminant23_classFactor_entire
#print axioms discriminant23_classFactor_zero_iff_fold
#print axioms discriminant23_classFactor_eq_classSeries
#print axioms discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
#print axioms discriminant23_classFactor_pairedLogDeriv_hasSum
#print axioms discriminant23_classFactor_rationalLogDeriv_hasSum

end
end FieldTarget
