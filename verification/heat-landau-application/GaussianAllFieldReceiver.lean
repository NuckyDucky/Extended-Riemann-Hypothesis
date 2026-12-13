import GaussianAllFieldDegree
import GaussianPoleReceiver

/-! Replace only the historical analytic receiver. The original centered
arithmetic, entire regularization, pole cancellation, and functional
equation reflection are reused for arbitrary number fields. -/
namespace FieldTarget
open Complex ArtinPrimitiveRootsConjecture ERH.ExternalResearch DyadicPrimeWindow
open scoped Classical ComplexConjugate
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem allFieldGaussian_hasSum {Z R A : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hR : ∀ w ≠ 1, R w = (w-1)*Z w)
    (hAe : ∀ w ≠ 1, A w = riemannZeta w-(w-1)⁻¹)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum (fun n => (allFieldGaussianCoeff K n:ℂ)) s
      (logDeriv R s -
        (-(A + RationalPrimePowers.correction (GaussianCenteredHistoric.fieldCoeff K))) s) := by
  have hC : 0 ≤ (Module.finrank ℚ K:ℝ) := by positivity
  obtain ⟨hKne,hK⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs
  have hPrime := RationalPrimePowers.prime_hasSum_sub_correction hC
    (GaussianCenteredHistoric.fieldCoeff_le K)
    (fun n hn => by simp [GaussianCenteredHistoric.fieldCoeff,numberFieldMangoldt_off_primePowers K hn])
    (by linarith : 1/2<s.re) hK
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have heq : LSeriesHasSum (fun n => (GaussianCenteredHistoric.centeredDedekindPrimeScore K n:ℂ)) s
      (logDeriv R s -
        (-(A + RationalPrimePowers.correction (GaussianCenteredHistoric.fieldCoeff K))) s) := by
    rw [GaussianCenteredHistoric.centeredDedekindPrimeScore_cast K,Pi.neg_apply,Pi.add_apply,
      hAe s hs1,GaussianCenteredHistoric.logDeriv_regularization_eq K hZ hR hs hKne]
    convert (LSeriesHasSum_one hs).sub hPrime using 1
    ring
  exact (LSeriesHasSum_congr s _ (fun {n} hn => by simp [allFieldGaussianCoeff,hn])).mpr heq

theorem allFieldGaussian_poleData {Z R A : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z)
    (hRd : Differentiable ℂ R) (hR : ∀ w ≠ 1,R w=(w-1)*Z w)
    (hAd : Differentiable ℂ A) (hAe : ∀ w ≠ 1,A w=riemannZeta w-(w-1)⁻¹) :
    Deduction.PoleData (logGaussian (allFieldGaussianCoeff K))
      (fun z => GaussianLandau.gaussianTransform (allFieldGaussianCoeff K) R
        (-(A+RationalPrimePowers.correction (GaussianCenteredHistoric.fieldCoeff K)))
        (z+((1/2:ℝ):ℂ))) (shiftedZeros R (1/2)) := by
  have hC : 0 ≤ (Module.finrank ℚ K:ℝ) := by positivity
  have hRne : R 2 ≠ 0 := by
    rw [hR 2 (by norm_num),hZ.2 2 (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (by norm_num)).1
  have hAZ : AnalyticOnNhd ℂ A {s : ℂ | 1/2<s.re} := fun s _ => hAd.analyticAt s
  have hAnalytic : AnalyticOnNhd ℂ
      (-(A+RationalPrimePowers.correction (GaussianCenteredHistoric.fieldCoeff K)))
      {s : ℂ | 1/2<s.re} :=
    (hAZ.add (RationalPrimePowers.correction_analyticOnNhd hC
      (GaussianCenteredHistoric.fieldCoeff_le K))).neg
  apply GaussianLandau.gaussian_poleData_of_hasSum (B:=((Module.finrank ℚ K:ℝ)+1))
  · positivity
  · exact allFieldGaussianCoeff_bound K
  · exact fun s _ => hRd.analyticAt s
  · exact hAnalytic
  · exact ⟨2,by norm_num,hRne⟩
  · intro s hs
    exact allFieldGaussian_hasSum K hZ hR hAe hs

def AllFieldGaussianAreaBudget : Prop :=
  ∀ κ : ℝ, 0<κ → κ<1/2 → ∃ δ>0, ∀ U₀ : ℝ, ∃ U≥U₀,
    windowPositiveArea (logGaussian (allFieldGaussianCoeff K)) 0 δ U ≤ Real.exp (κ*U)

/-- The same historical Landau window lemma controls every point in the
open right half-plane; the auxiliary exponent can be chosen below 1/2
even for points outside the open critical strip. -/
theorem allFieldGaussian_nonzero_right {Z R A : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z)
    (hRd : Differentiable ℂ R) (hR : ∀ w ≠ 1,R w=(w-1)*Z w)
    (hAd : Differentiable ℂ A) (hAe : ∀ w ≠ 1,A w=riemannZeta w-(w-1)⁻¹)
    (hArea : AllFieldGaussianAreaBudget K) {w : ℂ} (hw : 1/2<w.re) : R w ≠ 0 := by
  let κ := min (1/4:ℝ) ((w.re-1/2)/2)
  have hκ : 0<κ := lt_min (by norm_num) (by linarith)
  have hκ' : κ<1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨δ,hδ,hW⟩ := hArea κ hκ hκ'
  let z := w-((1/2:ℝ):ℂ)
  have hzr : κ<z.re := by
    simp only [z,Complex.sub_re,Complex.ofReal_re]
    have h := min_le_right (1/4:ℝ) ((w.re-1/2)/2)
    dsimp only [κ]
    linarith
  intro hz
  have hMem : z ∈ shiftedZeros R (1/2) :=
    ⟨hκ.trans hzr,by simpa only [z,sub_add_cancel] using hz⟩
  have hp := allFieldGaussian_poleData K hZ hRd hR hAd hAe
  exact (not_le_of_gt hzr) (Deduction.landau_window hp hκ (by linarith) hδ
    (windowHypU_of_cofinal_area hp hκ.le hW) z hMem)

/-- Actual pole-regularized field statement, including the entire open
right half-plane. The arithmetic input is only the cofinal Gaussian budget. -/
theorem allFieldGaussian_regularized_line (hArea : AllFieldGaussianAreaBudget K) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧
      (∀ s : ℂ, 1<s.re → R s=(s-1)*NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0<s.re → R s=0 → s.re=1/2) := by
  obtain ⟨Z,hZ,hReflect⟩ := exists_dedekind_continuation_with_reflection K
  obtain ⟨R,hRd,hR⟩ := exists_entire_dedekind_regularization hZ
  obtain ⟨A,hAd,hAe⟩ := GaussianCenteredHistoric.exists_entire_riemannZeta_sub_pole
  have hRight : ∀ w : ℂ, 1/2<w.re → R w≠0 := fun w hw =>
    allFieldGaussian_nonzero_right K hZ hRd hR hAd hAe hArea hw
  refine ⟨R,hRd,?_,?_⟩
  · intro s hs
    rw [hR s (by rintro rfl; norm_num at hs),hZ.2 s hs]
  · intro w hw0 hz
    apply le_antisymm (le_of_not_gt (fun h => hRight w h hz))
    by_contra! hlt
    have hw1 : w.re<1 := by linarith
    have hwne : w≠1 := by rintro rfl; norm_num at hw1
    have hZzero : Z w=0 := (mul_eq_zero.mp ((hR w hwne).symm.trans hz)).resolve_left
      (sub_ne_zero.mpr hwne)
    let w' := 1-conj w
    have hRe : w'.re=1-w.re := by simp [w']
    have hw' : w'≠1 := by
      intro h
      rw [h] at hRe
      norm_num at hRe
      linarith
    apply hRight w' (by rw [hRe]; linarith)
    rw [hR w' hw',hReflect w hw0 hw1 hZzero,mul_zero]

end
end FieldTarget

#print axioms FieldTarget.allFieldGaussian_hasSum
#print axioms FieldTarget.allFieldGaussian_poleData
#print axioms FieldTarget.allFieldGaussian_nonzero_right
#print axioms FieldTarget.allFieldGaussian_regularized_line
