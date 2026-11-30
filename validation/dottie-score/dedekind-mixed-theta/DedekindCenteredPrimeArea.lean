import DedekindGaloisSplitCells

/-! Center the prime window on the count of integers in the same window.
The constant Dirichlet series cancels the pole of the field's logarithmic
derivative, so this criterion only needs the field's arithmetic estimate. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex DyadicPrimeWindow Filter Finset
open DedekindZetaZeroFree.AbelianQuotient (entire_division_at_zero)
open scoped Classical ComplexConjugate Topology

noncomputable section

private theorem exists_entire_riemannZeta_sub_pole :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      ∀ w ≠ 1, A w = riemannZeta w - (w - 1)⁻¹ := by
  let F (z : ℂ) := riemannZetaRegularized (z + 1) - 1
  have hF : Differentiable ℂ F :=
    (differentiable_riemannZetaRegularized.comp (differentiable_id.add_const 1)).sub_const 1
  have hF₀ : F 0 = 0 := by
    simp [F, riemannZetaRegularized, DirichletCharacter.LFunctionTrivChar₁]
  obtain ⟨U, hU, hEq⟩ := entire_division_at_zero F hF hF₀
  refine ⟨fun w ↦ U (w - 1), hU.comp (differentiable_id.sub_const 1), ?_⟩
  intro w hw
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hAt := hEq (w - 1)
  change riemannZetaRegularized ((w - 1) + 1) - 1 = (w - 1) * U (w - 1) at hAt
  rw [sub_add_cancel, riemannZetaRegularized_eq_mul hw] at hAt
  apply mul_left_cancel₀ hne
  rw [← hAt, mul_sub, mul_inv_cancel₀ hne]

variable (K : Type*) [Field K] [NumberField K]

/-- Each integer contributes one, and each rational prime subtracts the
norm-regrouped von Mangoldt coefficient of the field. -/
def centeredDedekindPrimeScore (n : ℕ) : ℝ :=
  1 - if n.Prime then numberFieldMangoldt K n else 0

private abbrev fieldCoeff (n : ℕ) : ℂ := (numberFieldMangoldt K n : ℂ)

private theorem fieldCoeff_le (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    ‖fieldCoeff K (p ^ k)‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hmass : (residueDegreeMass K p k : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast residueDegreeMass_le_finrank K hp k
  rw [fieldCoeff, numberFieldMangoldt_primePower K hp (by omega), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
  exact mul_le_mul_of_nonneg_right hmass hlog

private theorem centeredDedekindPrimeScore_cast :
    (fun n ↦ (centeredDedekindPrimeScore K n : ℂ)) =
      1 - RationalPrimePowers.primeCoefficients (fieldCoeff K) := by
  funext n
  by_cases hp : n.Prime <;>
    simp [centeredDedekindPrimeScore, RationalPrimePowers.primeCoefficients, hp]

private theorem logDeriv_regularization_eq {Z R : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hR : ∀ w ≠ 1, R w = (w - 1) * Z w) {s : ℂ} (hs : 1 < s.re)
    (hK : NumberField.dedekindZeta K s ≠ 0) :
    logDeriv R s = (s - 1)⁻¹ + logDeriv (NumberField.dedekindZeta K) s := by
  have hs₁ : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have hA : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : Z =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
    filter_upwards [hA] with w hw using hZ.2 w hw
  have hKdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
    (hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs₁)).congr_of_eventuallyEq hEq.symm
  have hNear : R =ᶠ[𝓝 s] fun w ↦ (w - 1) * NumberField.dedekindZeta K w := by
    filter_upwards [hEq, isOpen_ne.mem_nhds hs₁] with w hEq' hw
    rw [hR w hw, hEq']
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s := by fun_prop
  rw [(logDeriv_congr_nhds hNear).eq_of_nhds,
    logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) s (sub_ne_zero.mpr hs₁) hK hsub hKdiff]
  simp [logDeriv]

private theorem centeredPrime_poleData {Z R A : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hRdiff : Differentiable ℂ R) (hR : ∀ w ≠ 1, R w = (w - 1) * Z w)
    (hA : Differentiable ℂ A) (hAe : ∀ w ≠ 1, A w = riemannZeta w - (w - 1)⁻¹) :
    Deduction.PoleData (logWindow (centeredDedekindPrimeScore K) (1 / 2))
      (fun z ↦ correctedTransform R (-(A + RationalPrimePowers.correction (fieldCoeff K)))
        (z + ((1 / 2 : ℝ) : ℂ))) (shiftedZeros R (1 / 2)) := by
  have hC : 0 ≤ (Module.finrank ℚ K : ℝ) := by positivity
  have hRne : R 2 ≠ 0 := by
    rw [hR 2 (by norm_num), hZ.2 2 (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (by norm_num)).1
  have hAZ : AnalyticOnNhd ℂ A {s : ℂ | 1 / 2 < s.re} := fun s _ ↦ hA.analyticAt s
  have hAnalytic : AnalyticOnNhd ℂ (-(A + RationalPrimePowers.correction (fieldCoeff K)))
      {s : ℂ | 1 / 2 < s.re} :=
    (hAZ.add (RationalPrimePowers.correction_analyticOnNhd hC (fieldCoeff_le K))).neg
  apply poleData_of_hasSum (by norm_num) (fun s _ ↦ hRdiff.analyticAt s) hAnalytic
    ⟨2, by norm_num, hRne⟩
  intro s hs
  obtain ⟨hKne, hK⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs
  have hPrime := RationalPrimePowers.prime_hasSum_sub_correction hC (fieldCoeff_le K)
    (fun n hn ↦ by simp [fieldCoeff, numberFieldMangoldt_off_primePowers K hn])
    (by linarith : 1 / 2 < s.re) hK
  have hs₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [centeredDedekindPrimeScore_cast K, Pi.neg_apply, Pi.add_apply, hAe s hs₁,
    logDeriv_regularization_eq K hZ hR hs hKne]
  convert (LSeriesHasSum_one hs).sub hPrime using 1
  ring

/-- A cofinal upper bound on the positive area of the centered field score
excludes all critical-strip zeros off the line. -/
theorem dedekindZetaRH_of_centered_primeArea
    (hArea : CofinalPositiveCellArea (fun m ↦ ∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n)) :
    DedekindZetaRH K := by
  obtain ⟨Z, hZ, hReflect⟩ := exists_dedekind_continuation_with_reflection K
  obtain ⟨R, hRd, hR⟩ := exists_entire_dedekind_regularization hZ
  obtain ⟨A, hAd, hAe⟩ := exists_entire_riemannZeta_sub_pole
  have hPole := centeredPrime_poleData K hZ hRd hR hAd hAe
  apply (dedekindZetaRH_iff_strip hZ).mpr
  have hRight (w : ℂ) (hgt : 1 / 2 < w.re) (hlt : w.re < 1) (hz : Z w = 0) : False := by
    let κ := (w.re - 1 / 2) / 2
    have hk : 0 < κ := by dsimp [κ]; linarith
    have hk' : κ < 1 / 2 := by dsimp [κ]; linarith
    obtain ⟨δ, hδ, hWindow⟩ := hArea κ hk hk'
    have hIntegral : ∀ U₀ : ℝ, ∃ U ≥ U₀,
        windowPositiveArea (logWindow (centeredDedekindPrimeScore K) (1 / 2)) 0 δ U ≤
          Real.exp (κ * U) := by
      intro U₀
      obtain ⟨U, hU₀, hU, hA⟩ := hWindow U₀
      rw [positiveAreaCellSum_eq_windowPositiveArea _ (by norm_num) hU hδ.le] at hA
      exact ⟨U, hU₀, hA⟩
    let z : ℂ := w - ((1 / 2 : ℝ) : ℂ)
    have hzre : κ < z.re := by
      simp only [z, Complex.sub_re, Complex.ofReal_re, κ]
      linarith
    have hw : w ≠ 1 := by rintro rfl; norm_num at hlt
    have hZero : z ∈ shiftedZeros R (1 / 2) := by
      refine ⟨hk.trans hzre, ?_⟩
      have hBack : z + ((1 / 2 : ℝ) : ℂ) = w := sub_add_cancel w _
      rw [hBack, hR w hw, hz, mul_zero]
    exact (not_le_of_gt hzre) (Deduction.landau_window hPole hk (by linarith) hδ
      (windowHypU_of_cofinal_area hPole hk.le hIntegral) z hZero)
  intro w hw0 hw1 hz
  apply le_antisymm (le_of_not_gt (fun hgt ↦ hRight w hgt hw1 hz))
  by_contra! hlt
  have hMirrorRe : (1 - conj w).re = 1 - w.re := by simp
  exact hRight (1 - conj w) (by rw [hMirrorRe]; linarith)
    (by rw [hMirrorRe]; linarith) (hReflect w hw0 hw1 hz)


/-- Count the integers in the cell and subtract the field's log mass
on completely split rational primes. -/
def centeredSplitPrimeCellScore (m : ℕ) : ℝ :=
  ((m - m / 2 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ) *
    ∑ p ∈ ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K), Real.log p

private theorem cellIndices_card (m : ℕ) : (cellIndices m).card = m - m / 2 := by
  have h : cellIndices m = Finset.Ioc (m / 2) m := by
    ext n
    simp only [cellIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [h, Nat.card_Ioc]

/-- Past the discriminant cutoff, the centered cell score is an integer
count minus the log mass of the completely split primes. -/
theorem centeredDedekindPrimeCellSum_eq_splitPrimeCellScore [IsGalois ℚ K] {m : ℕ}
    (hm : 2 * (NumberField.discr K).natAbs ≤ m) :
    (∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n) = centeredSplitPrimeCellScore K m := by
  have hPoint (n : ℕ) : centeredDedekindPrimeScore K n =
      1 + dedekindPrimeScore K n - if n.Prime then Real.log n else 0 := by
    by_cases hp : n.Prime
    · simp only [centeredDedekindPrimeScore, hp, ↓reduceIte, dedekindPrimeScore_prime K hp]
      have hMass := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
      rw [pow_one] at hMass
      rw [hMass]
      ring
    · simp [centeredDedekindPrimeScore, hp, dedekindPrimeScore_nonprime K hp]
  simp_rw [hPoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.sum_filter, dedekindPrimeCellSum_eq_splitPrimeCellScore K hm,
    splitPrimeCellScore, centeredSplitPrimeCellScore, cellIndices_card]
  ring

/-- A cofinal area bound for completely split primes on rational Galois
fields suffices for Dedekind RH for every number field. -/
theorem dedekindZetaRH_of_galois_centeredSplitPrimeAreas
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      CofinalPositiveCellArea (centeredSplitPrimeCellScore L)) : DedekindZetaRH K :=
  dedekindZetaRH_of_all_galois_over_rat (fun L _ _ _ ↦
    dedekindZetaRH_of_centered_primeArea L
      ((cofinalPositiveCellArea_congr (M := 2 * (NumberField.discr L).natAbs)
        (fun _ hm ↦ centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L hm)).mpr (hArea L))) K

#print axioms centeredPrime_poleData
#print axioms dedekindZetaRH_of_centered_primeArea
#print axioms centeredDedekindPrimeCellSum_eq_splitPrimeCellScore
#print axioms dedekindZetaRH_of_galois_centeredSplitPrimeAreas

end
end FieldTarget
