import DedekindCenteredPrimeArea
import DedekindSolvableQuotient

/-! Relative prime windows for an entire Dedekind zeta factor. The lower
field's norm coefficients cancel the part of the upper count already
handled downstairs. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex DyadicPrimeWindow Filter Finset
open scoped Classical ComplexConjugate NumberField Topology
open private fieldCoeff_le from DedekindCenteredPrimeArea
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- Use the difference of the two prime scores, so the rational reference
cancels at every integer. -/
def relativeDedekindPrimeScore (n : ℕ) : ℝ :=
  dedekindPrimeScore L n - dedekindPrimeScore K n

/-- The relative arithmetic input, using exact integration over the
cutoff cells. -/
def RelativeDedekindPrimeArea : Prop :=
  CofinalPositiveCellArea (fun m ↦ ∑ n ∈ cellIndices m, relativeDedekindPrimeScore K L n)

theorem relativeDedekindPrimeScore_at_prime {p : ℕ} (hp : p.Prime) :
    relativeDedekindPrimeScore K L p =
      ((residueDegreeMass K p 1 : ℝ) - (residueDegreeMass L p 1 : ℝ)) * Real.log p := by
  rw [relativeDedekindPrimeScore, dedekindPrimeScore_prime K hp, dedekindPrimeScore_prime L hp]
  ring

/-- In a late cell the relative score compares only the degree-weighted
log masses of the completely split primes of the two fields. -/
theorem relativeDedekindPrimeCellSum_eq_splitDifference
    [IsGalois ℚ K] [IsGalois ℚ L] {m : ℕ}
    (hK : 2 * (NumberField.discr K).natAbs ≤ m) (hL : 2 * (NumberField.discr L).natAbs ≤ m) :
    (∑ n ∈ cellIndices m, relativeDedekindPrimeScore K L n) =
      centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m := by
  rw [← centeredDedekindPrimeCellSum_eq_splitPrimeCellScore K hK,
    ← centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L hL, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · have hKcoeff := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
    have hLcoeff := numberFieldMangoldt_primePower L hp (k := 1) Nat.zero_lt_one
    rw [pow_one] at hKcoeff hLcoeff
    simp only [centeredDedekindPrimeScore, hp, ↓reduceIte, hKcoeff, hLcoeff,
      relativeDedekindPrimeScore_at_prime K L hp]
    ring
  · simp [relativeDedekindPrimeScore, centeredDedekindPrimeScore, hp,
      dedekindPrimeScore_nonprime K hp, dedekindPrimeScore_nonprime L hp]

theorem relativeDedekindPrimeArea_iff_splitDifference [IsGalois ℚ K] [IsGalois ℚ L] :
    RelativeDedekindPrimeArea K L ↔
      CofinalPositiveCellArea (fun m ↦ centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m) := by
  apply cofinalPositiveCellArea_congr
    (M := max (2 * (NumberField.discr K).natAbs) (2 * (NumberField.discr L).natAbs))
  intro m hm
  exact relativeDedekindPrimeCellSum_eq_splitDifference K L
    ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)


/-- Complete splitting descends in a tower at primes outside the two
discriminants. -/
theorem rationalPrimeSplitsCompletely_of_tower
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (hK : ¬ (p : ℤ) ∣ NumberField.discr K) (hL : ¬ (p : ℤ) ∣ NumberField.discr L)
    (hSplit : rationalPrimeSplitsCompletely L p) : rationalPrimeSplitsCompletely K p := by
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  let : Fact p.Prime := ⟨hp⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 K) I
  let : P.val.IsPrime := P.property.1
  let : P.val.LiesOver I := P.property.2
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) P.val
  let : Q.val.IsPrime := Q.property.1
  let : Q.val.LiesOver P.val := Q.property.2
  let : Q.val.LiesOver I := Ideal.LiesOver.trans Q.val P.val I
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  let : MulSemiringAction Gal(L/ℚ) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have hCountL := galois_unramified_prime_count L hp hL
  change (I.primesOver (𝓞 L)).ncard * I.inertiaDegIn (𝓞 L) = Module.finrank ℚ L at hCountL
  change (I.primesOver (𝓞 L)).ncard = Module.finrank ℚ L at hSplit
  have hfL : I.inertiaDegIn (𝓞 L) = 1 := by
    have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [hSplit, mul_one] using hCountL
  have hQ : Q.val.inertiaDeg ℤ = 1 :=
    (Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(L/ℚ)).symm.trans hfL
  have hDiv : P.val.inertiaDeg ℤ ∣ Q.val.inertiaDeg ℤ :=
    Ideal.inertiaDeg_below_dvd (R := ℤ) P.val Q.val
  have hP : P.val.inertiaDeg ℤ = 1 := Nat.dvd_one.mp (hQ ▸ hDiv)
  have hfK : I.inertiaDegIn (𝓞 K) = 1 :=
    (Ideal.inertiaDegIn_eq_inertiaDeg I P.val Gal(K/ℚ)).trans hP
  have hCountK := galois_unramified_prime_count K hp hK
  change (I.primesOver (𝓞 K)).ncard * I.inertiaDegIn (𝓞 K) = Module.finrank ℚ K at hCountK
  change (I.primesOver (𝓞 K)).ncard = Module.finrank ℚ K
  simpa only [hfK, mul_one] using hCountK

/-- A prime that fails to split downstairs has zero relative weight.
The two surviving weights distinguish failure and success upstairs. -/
theorem relativeDedekindPrimeScore_of_splitTower
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (hK : ¬ (p : ℤ) ∣ NumberField.discr K) (hL : ¬ (p : ℤ) ∣ NumberField.discr L) :
    relativeDedekindPrimeScore K L p =
      if rationalPrimeSplitsCompletely K p then
        ((Module.finrank ℚ K : ℝ) -
          if rationalPrimeSplitsCompletely L p then (Module.finrank ℚ L : ℝ) else 0) * Real.log p
      else 0 := by
  rw [relativeDedekindPrimeScore_at_prime K L hp, residueDegreeMass_one_eq_splitDegree K hp hK,
    residueDegreeMass_one_eq_splitDegree L hp hL]
  by_cases hs : rationalPrimeSplitsCompletely K p
  · by_cases hUp : rationalPrimeSplitsCompletely L p <;> simp [hs, hUp]
  · have hUp : ¬ rationalPrimeSplitsCompletely L p := fun h ↦
      hs (rationalPrimeSplitsCompletely_of_tower K L hp hK hL h)
    simp [hs, hUp]

private def relativeCoeff (n : ℕ) : ℂ :=
  (numberFieldMangoldt K n : ℂ) - (numberFieldMangoldt L n : ℂ)

private theorem relativeCoeff_le (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    ‖relativeCoeff K L (p ^ k)‖ ≤
      ((Module.finrank ℚ K : ℝ) + (Module.finrank ℚ L : ℝ)) * Real.log p := by
  rw [relativeCoeff, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (fieldCoeff_le K p hp k hk) (fieldCoeff_le L p hp k hk))

private theorem relativePrimeScore_cast :
    (fun n ↦ (relativeDedekindPrimeScore K L n : ℂ)) =
      RationalPrimePowers.primeCoefficients (relativeCoeff K L) := by
  funext n
  by_cases hp : n.Prime
  · have hKcoeff := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
    have hLcoeff := numberFieldMangoldt_primePower L hp (k := 1) Nat.zero_lt_one
    rw [pow_one] at hKcoeff hLcoeff
    simp [relativeDedekindPrimeScore_at_prime K L hp, RationalPrimePowers.primeCoefficients,
      hp, relativeCoeff, hKcoeff, hLcoeff, sub_mul]
  · simp [relativeDedekindPrimeScore, RationalPrimePowers.primeCoefficients, hp,
      dedekindPrimeScore_nonprime K hp, dedekindPrimeScore_nonprime L hp]

private theorem relativeCoeff_hasSum {ZK ZL g : ℂ → ℂ} (hK : IsDedekindZeta K ZK)
    (hL : IsDedekindZeta L ZL) (hg : AnalyticOnNhd ℂ g {w | 1 / 2 < w.re})
    (hprod : ∀ w, 1 < w.re → ZL w = g w * ZK w) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (relativeCoeff K L) s (logDeriv g s) := by
  obtain ⟨hKN, hKs⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs
  obtain ⟨hLN, hLs⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum L hs
  have hs₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  have hsOpen : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : NumberField.dedekindZeta L =ᶠ[𝓝 s] g * NumberField.dedekindZeta K := by
    filter_upwards [hsOpen] with w hw
    rw [Pi.mul_apply, ← hL.2 w hw, ← hK.2 w hw, hprod w hw]
  have hKNear : ZK =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
    filter_upwards [hsOpen] with w hw using hK.2 w hw
  have hKD : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
    (hK.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs₁)).congr_of_eventuallyEq hKNear.symm
  have hgN : g s ≠ 0 := fun hz ↦ hLN (by simpa only [Pi.mul_apply, hz, zero_mul] using hEq.eq_of_nhds)
  have hlog : logDeriv (NumberField.dedekindZeta L) s =
      logDeriv g s + logDeriv (NumberField.dedekindZeta K) s := by
    rw [(logDeriv_congr_nhds hEq).eq_of_nhds]
    have hsHalf : s ∈ {w : ℂ | 1 / 2 < w.re} := by
      change 1 / 2 < s.re
      linarith
    exact logDeriv_fun_mul s hgN hKN (hg s hsHalf).differentiableAt hKD
  convert hKs.sub hLs using 1
  · rfl
  · rw [hlog]
    ring

private theorem relativePrime_poleData {ZK ZL g : ℂ → ℂ} (hK : IsDedekindZeta K ZK)
    (hL : IsDedekindZeta L ZL) (hg : AnalyticOnNhd ℂ g {w | 1 / 2 < w.re})
    (hprod : ∀ w, 1 < w.re → ZL w = g w * ZK w) :
    Deduction.PoleData (logWindow (relativeDedekindPrimeScore K L) (1 / 2))
      (fun z ↦ correctedTransform g (RationalPrimePowers.correction (relativeCoeff K L))
        (z + ((1 / 2 : ℝ) : ℂ))) (shiftedZeros g (1 / 2)) := by
  have hC : 0 ≤ (Module.finrank ℚ K : ℝ) + (Module.finrank ℚ L : ℝ) := by positivity
  have hgne : g 2 ≠ 0 := by
    intro hz
    have hZL : ZL 2 ≠ 0 := by
      rw [hL.2 2 (by norm_num)]
      exact (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum L (by norm_num)).1
    exact hZL (by rw [hprod 2 (by norm_num), hz, zero_mul])
  apply poleData_of_hasSum (by norm_num) hg
    (RationalPrimePowers.correction_analyticOnNhd hC (relativeCoeff_le K L)) ⟨2, by norm_num, hgne⟩
  intro s hs
  rw [relativePrimeScore_cast K L]
  exact RationalPrimePowers.prime_hasSum_sub_correction hC (relativeCoeff_le K L)
    (fun n hn ↦ by simp [relativeCoeff, numberFieldMangoldt_off_primePowers K hn,
      numberFieldMangoldt_off_primePowers L hn])
    (by linarith) (relativeCoeff_hasSum K L hK hL hg hprod hs)

/-- The signed-window argument only needs a factor holomorphic on the
half-plane where zeros are tested, and the product identity on `Re s > 1`. -/
theorem dedekindRelativeFactor_nonzero_right_of_cofinal_areas_of_analytic {ZK ZL g : ℂ → ℂ}
    (hK : IsDedekindZeta K ZK) (hL : IsDedekindZeta L ZL)
    (hg : AnalyticOnNhd ℂ g {w | 1 / 2 < w.re})
    (hprod : ∀ w, 1 < w.re → ZL w = g w * ZK w) (hArea : RelativeDedekindPrimeArea K L)
    {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) : g w ≠ 0 := by
  let κ := (w.re - 1 / 2) / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ' : κ < 1 / 2 := by dsimp [κ]; linarith
  obtain ⟨δ, hδ, hWindow⟩ := hArea κ hκ hκ'
  have hIntegral : ∀ U₀ : ℝ, ∃ U ≥ U₀,
      windowPositiveArea (logWindow (relativeDedekindPrimeScore K L) (1 / 2)) 0 δ U ≤
        Real.exp (κ * U) := by
    intro U₀
    obtain ⟨U, hU₀, hU, hA⟩ := hWindow U₀
    rw [positiveAreaCellSum_eq_windowPositiveArea _ (by norm_num) hU hδ.le] at hA
    exact ⟨U, hU₀, hA⟩
  let z := w - ((1 / 2 : ℝ) : ℂ)
  have hzre : κ < z.re := by simp only [z, sub_re, ofReal_re, κ]; linarith
  intro hz
  have hzMem : z ∈ shiftedZeros g (1 / 2) :=
    ⟨hκ.trans hzre, by simpa only [z, sub_add_cancel] using hz⟩
  have hPole := relativePrime_poleData K L hK hL hg hprod
  exact (not_le_of_gt hzre) (Deduction.landau_window hPole hκ (by linarith) hδ
    (windowHypU_of_cofinal_area hPole hκ.le hIntegral) z hzMem)

/-- The relative area estimate controls an entire factor's right-half
strip zeros before any zero-location claim for the lower field. -/
theorem dedekindRelativeFactor_nonzero_right_of_cofinal_areas {ZK ZL g : ℂ → ℂ}
    (hK : IsDedekindZeta K ZK) (hL : IsDedekindZeta L ZL) (hg : Differentiable ℂ g)
    (hprod : ∀ w ≠ 1, ZL w = g w * ZK w) (hArea : RelativeDedekindPrimeArea K L)
    {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) : g w ≠ 0 :=
  dedekindRelativeFactor_nonzero_right_of_cofinal_areas_of_analytic K L hK hL
    (fun s _ ↦ hg.analyticAt s)
    (fun s hs ↦ hprod s (by rintro rfl; norm_num at hs)) hArea hlo hhi

theorem dedekindZetaRH_of_solvable_relative_prime_area (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Group.IsSolvable (L ≃ₐ[K] L)] (hBase : DedekindZetaRH K)
    (hArea : RelativeDedekindPrimeArea K L) : DedekindZetaRH L := by
  obtain ⟨ZK, hKd, hKs⟩ := DedekindZetaZeroFree.AbelianQuotient.zetaContinuation K
  have hK : IsDedekindZeta K ZK := ⟨hKd, hKs⟩
  obtain ⟨ZL, hL, hReflect⟩ := exists_dedekind_continuation_with_reflection L
  obtain ⟨g, hd, hprod⟩ := dedekind_entire_factor_of_solvable_galois K L hK hL
  apply (dedekindZetaRH_iff_strip hL).mpr
  have hRight (w : ℂ) (hlo : 1 / 2 < w.re) (hhi : w.re < 1) (hz : ZL w = 0) : False := by
    have hw : w ≠ 1 := by rintro rfl; norm_num at hhi
    rw [hprod w hw, mul_eq_zero] at hz
    rcases hz with hg | hb
    · exact dedekindRelativeFactor_nonzero_right_of_cofinal_areas K L hK hL hd hprod hArea hlo hhi hg
    · exact hlo.ne' (hBase ZK hK w (by linarith) hhi hb)
  intro w hlo hhi hz
  apply le_antisymm (le_of_not_gt (fun hw ↦ hRight w hw hhi hz))
  by_contra! hw
  have hre : (1 - conj w).re = 1 - w.re := by simp
  exact hRight (1 - conj w) (by rw [hre]; linarith) (by rw [hre]; linarith) (hReflect w hlo hhi hz)

/-- In a solvable normal field the rational Dirichlet premise handles the
abelianization. The remaining estimate is relative to its fixed field. -/
theorem dedekindZetaRH_of_dirichlet_and_commutator_prime_area
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Group.IsSolvable (L ≃ₐ[ℚ] L)]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : RelativeDedekindPrimeArea (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L) :
    DedekindZetaRH L := by
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  let e := IntermediateField.subgroupEquivAlgEquiv (commutator (L ≃ₐ[ℚ] L))
  let : Group.IsSolvable (L ≃ₐ[F] L) :=
    Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective
  exact dedekindZetaRH_of_solvable_relative_prime_area F L
    (dedekindZetaRH_of_dirichlet_of_abelian hD F) hArea

#print axioms relativeDedekindPrimeScore_at_prime
#print axioms relativeDedekindPrimeCellSum_eq_splitDifference
#print axioms relativeDedekindPrimeArea_iff_splitDifference
#print axioms rationalPrimeSplitsCompletely_of_tower
#print axioms relativeDedekindPrimeScore_of_splitTower
#print axioms dedekindRelativeFactor_nonzero_right_of_cofinal_areas_of_analytic
#print axioms dedekindRelativeFactor_nonzero_right_of_cofinal_areas
#print axioms dedekindZetaRH_of_solvable_relative_prime_area
#print axioms dedekindZetaRH_of_dirichlet_and_commutator_prime_area

end
end FieldTarget
