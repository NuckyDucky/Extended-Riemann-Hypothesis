import OrientedSexticPlanimeter

/-! Realize the archived 829 cycle labels by choosing actual places of the sextic tower. -/

namespace PrimeHorn.Planimeter

open FieldTarget Finset IsDedekindDomain DyadicPrimeWindow InnerPaint
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField Pointwise Classical
open private count_eq from PrimeHornFlip829
open private roots_fixed_of_frob_card frobenius_cubic_fixed_count from Discriminant23CubicRootTrace

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "G23" => (L23 ≃ₐ[ℚ] L23)

/-- Moving the upper prime by an automorphism realizes its conjugate action. -/
theorem exists_sexticPlaces_conjugate_action {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (P : SexticPlaces hp) (s : Equiv.Perm (Fin 3)) :
    ∃ Q : SexticPlaces hp, Q.action = s * P.action * s⁻¹ := by
  let J := cutoffRationalPrime hp
  let τ := discriminant23GaloisPermutation.symm s
  let : P.lower.asIdeal.LiesOver J.asIdeal := P.lower_over
  let : P.upper.asIdeal.LiesOver P.lower.asIdeal := P.upper_over
  let : P.upper.asIdeal.LiesOver J.asIdeal := Ideal.LiesOver.trans _ P.lower.asIdeal _
  let U : HeightOneSpectrum (𝓞 L23) :=
    ⟨τ • P.upper.asIdeal, inferInstance, by
      intro h
      apply P.upper.ne_bot
      simpa only [inv_smul_smul, Ideal.smul_bot] using
        congrArg (fun I : Ideal (𝓞 L23) => τ⁻¹ • I) h⟩
  have hU : U.asIdeal.LiesOver J.asIdeal := Ideal.LiesOver.smul _
  let : U.asIdeal.IsPrime := U.isPrime
  let B : HeightOneSpectrum (𝓞 F23) :=
    ⟨U.asIdeal.under (𝓞 F23), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 F23) U.ne_bot⟩
  have hB : B.asIdeal.LiesOver J.asIdeal := by
    refine ⟨?_⟩
    change J.asIdeal = (U.asIdeal.under (𝓞 F23)).under (𝓞 ℚ)
    rw [Ideal.under_under]
    exact hU.over
  let Q : SexticPlaces hp := ⟨B, U, hB, inferInstance⟩
  have hUnram := discriminant23_galois_unramified_at_rat_prime J
    ((cutoffRationalSpan_absNorm p).trans_ne h23) U hU
  have hInertia := (unramified_iff_inertia_bot J U hU).mp hUnram
  have hConj : IsArithFrobAt (𝓞 ℚ)
      (τ * discriminant23RationalFrobenius P.upper * τ⁻¹) U.asIdeal :=
    (discriminant23RationalFrobenius_isArith P.upper).conj τ
  have hEq := hConj.mul_inv_mem_inertia (discriminant23RationalFrobenius_isArith U)
  rw [hInertia, Subgroup.mem_bot, mul_inv_eq_one] at hEq
  refine ⟨Q, ?_⟩
  change discriminant23GaloisPermutation (discriminant23RationalFrobenius U) =
    s * discriminant23GaloisPermutation (discriminant23RationalFrobenius P.upper) * s⁻¹
  rw [← hEq, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

private theorem cycle_direction_conjugates : ∀ a : Equiv.Perm (Fin 3),
    s3StandardTrace a = -1 → ∀ turn : Bool, ∃ s : Equiv.Perm (Fin 3),
      cycleDirection (s * a * s⁻¹) = if turn then 1 else -1 := by
  decide +kernel

private theorem trace_eq_codes {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (P : SexticPlaces hp) :
    s3StandardTrace P.action = (sexticPrimeCodeCount p : ℤ) - 1 := by
  let : P.lower.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal := P.lower_over
  let : P.upper.asIdeal.LiesOver P.lower.asIdeal := P.upper_over
  have hover : P.upper.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal :=
    Ideal.LiesOver.trans _ P.lower.asIdeal _
  obtain ⟨hcard, hroots⟩ := roots_fixed_of_frob_card hp h23 P.upper hover
  let σ := discriminant23RationalFrobenius P.upper
  have hfixed := frobenius_cubic_fixed_count σ hcard
  rw [hroots, ← sexticPrimeCodeCount_eq_rootCount hp] at hfixed
  have htrace := discriminant23_standardTrace_eq_indicators σ
  simp only [discriminant23_sign_eq_one_iff_fixes_quadratic] at htrace
  change s3StandardTrace P.action = _ at htrace
  linarith only [htrace, hfixed]

private theorem code_zero_iff_active_turn {p : ℕ} (hp : p.Prime) (hm : p ∈ cellIndices 828) :
    sexticPrimeCodeCount p = 0 ↔ p ∈ activeTurns 828 := by
  have hcell : p ≤ 828 ∧ 828 < 2*p := by simpa [cellIndices, Nat.lt_succ_iff] using hm
  have hT : (Flip829.codeHits p).card = 0 ↔ p ∈ Flip829.turns := by
    rw [← Flip829.classified.1]
    simp [Flip829.checkedPrimes, hp, show p ∈ Icc 411 853 by simp; omega]
  rw [← count_eq hp.pos, hT]
  simp [activeTurns, active, hcell.1, hcell.2]

private theorem prime_of_active_turn {p : ℕ} (h : p ∈ activeTurns 828) : p.Prime := by
  have ht := (mem_filter.mp h).1
  rw [← Flip829.classified.1] at ht
  exact (mem_filter.mp ht).2.1

private theorem exists_display_place {p : ℕ} (hp : p.Prime) :
    ∃ P : SexticPlaces hp, p ∈ cellIndices 828 →
      cycleDirection P.action = if p ∈ activeTurns 828 then
        (if cubicMove p = .turn then 1 else -1) else 0 := by
  classical
  let Q := chooseSexticPlaces hp
  by_cases hm : p ∈ cellIndices 828
  · have hcell : p ≤ 828 ∧ 828 < 2*p := by simpa [cellIndices, Nat.lt_succ_iff] using hm
    have h23 : p ≠ 23 := by omega
    have htrace : s3StandardTrace Q.action = -1 ↔ p ∈ activeTurns 828 := by
      rw [trace_eq_codes hp h23 Q, ← code_zero_iff_active_turn hp hm]
      omega
    by_cases ht : p ∈ activeTurns 828
    · obtain ⟨s, hs⟩ := cycle_direction_conjugates Q.action (htrace.mpr ht) (decide (cubicMove p = .turn))
      obtain ⟨P, hP⟩ := exists_sexticPlaces_conjugate_action hp h23 Q s
      refine ⟨P, fun _ => ?_⟩
      rw [hP, hs, ite_eq_left ht]
      by_cases h : cubicMove p = .turn <;> simp [h]
    · exact ⟨Q, fun _ => by simp [cycleDirection, ht, mt htrace.mp ht]⟩
  · exact ⟨Q, fun h => (hm h).elim⟩

/-- One actual place choice realizes every archived orientation in the incoming 829 cell. -/
theorem exists_displayPlaceChoices_829 : ∃ P : PlaceChoices, ∀ p ∈ cellIndices 828,
    (if p.Prime ∧ p ≠ 23 then (cycleDirection (sexticStep P p) : ℝ) else 0) =
      if p ∈ activeTurns 828 then (if cubicMove p = .turn then 1 else -1) else 0 := by
  classical
  choose P hP using (fun p hp => exists_display_place (p := p) hp)
  refine ⟨P, fun p hm => ?_⟩
  have hcell : p ≤ 828 ∧ 828 < 2*p := by simpa [cellIndices, Nat.lt_succ_iff] using hm
  have h23 : p ≠ 23 := by omega
  by_cases hp : p.Prime
  · have hg : p.Prime ∧ p ≠ 23 := ⟨hp, h23⟩
    rw [ite_eq_left hg, sexticStep, dite_eq_left hg]
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hP p hp hm)
    by_cases ht : p ∈ activeTurns 828 <;> by_cases hd : cubicMove p = .turn <;>
      simpa [ht, hd] using h
  · simp [hp, mt prime_of_active_turn hp]

/-- The checked fixture is attained by the arithmetic planimeter of an actual place choice. -/
theorem exists_oriented_edge_829_eq_fixture : ∃ P : PlaceChoices,
    normalizedEdgeAt829 (orientedCellMass P 828) (orientedCellMass P 829) =
      Real.sqrt 3 * normalizedEdgeAt829 (fixtureCellMass 828) (fixtureCellMass 829) := by
  obtain ⟨P, hP⟩ := exists_displayPlaceChoices_829
  exact ⟨P, oriented_edge_829_eq_fixture_of_mark_agreement P hP⟩

end
end PrimeHorn.Planimeter

#print axioms PrimeHorn.Planimeter.exists_sexticPlaces_conjugate_action
#print axioms PrimeHorn.Planimeter.exists_displayPlaceChoices_829
#print axioms PrimeHorn.Planimeter.exists_oriented_edge_829_eq_fixture
