import DedekindGaloisSplitCells
import GaussianSharpMangoldt
import New.Analytic.Defs

/-! Compare the two complete-splitting predicates, and recover the rational prime-power
coefficient from the actual ideal von Mangoldt weights. -/

namespace FieldTarget.LiuStepFive
open NumberField Finset IsDedekindDomain
open scoped NumberField Classical
noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- The body of Liu's split predicate with its two finite-place abbreviations expanded. -/
def placeSplit (p : ℕ) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal →
    w.asIdeal.absNorm = p ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2

local notation "ratSpan" => fun (p : ℕ) ↦ Ideal.span ({(p : ℤ)} : Set ℤ)

private theorem place_tests {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    (w.asIdeal.absNorm = p ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2) ↔
      (w.asIdeal.inertiaDeg ℤ = 1 ∧ w.asIdeal.ramificationIdx ℤ = 1) := by
  let I := ratSpan p
  let : w.asIdeal.IsPrime := w.isPrime
  let : w.asIdeal.LiesOver I := (Ideal.liesOver_span_iff w.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hw)
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  have hmap : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by simp [I, Ideal.map_span]
  have hle : I.map (algebraMap ℤ (𝓞 K)) ≤ w.asIdeal := by
    rw [hmap, Ideal.span_singleton_le_iff_mem]
    exact hw
  have hf : w.asIdeal.absNorm = p ↔ w.asIdeal.inertiaDeg ℤ = 1 := by
    rw [← Ideal.pow_inertiaDeg p w.asIdeal]
    exact ⟨fun h ↦ Nat.pow_right_injective hp.one_lt (h.trans (pow_one p).symm),
      fun h ↦ by rw [h, pow_one]⟩
  have he := Ideal.ramificationIdx'_ne_one_iff hle
  rw [Ideal.ramificationIdx'_eq_ramificationIdx I w.asIdeal hI, hmap,
    Ideal.span_singleton_le_iff_mem] at he
  exact and_congr hf (by tauto)

/-- For any rational Galois field the two definitions agree at every prime, including ramified ones. -/
theorem placeSplit_iff_projectSplit [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    placeSplit K p ↔ rationalPrimeSplitsCompletely K p := by
  let I := ratSpan p
  let : Fact p.Prime := ⟨hp⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  have factor := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank] at factor
  constructor
  · intro h
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 K) I
    let : Q.val.IsPrime := Q.property.1
    let : Q.val.LiesOver I := Q.property.2
    let w : HeightOneSpectrum (𝓞 K) :=
      ⟨Q.val, Q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val⟩
    have hw : (p : 𝓞 K) ∈ w.asIdeal := by
      have hmem := (Ideal.mem_of_liesOver Q.val I (p : ℤ)).mp (Ideal.mem_span_singleton_self _)
      simpa [w] using hmem
    obtain ⟨hf, he⟩ := (place_tests K hp w hw).mp (h w hw)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx I Q.val Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(K/ℚ), he, hf, one_mul, mul_one] at factor
    exact factor
  · intro h w hw
    change (I.primesOver (𝓞 K)).ncard = Module.finrank ℚ K at h
    rw [h] at factor
    have hef : I.ramificationIdxIn (𝓞 K) * I.inertiaDegIn (𝓞 K) = 1 :=
      Nat.eq_of_mul_eq_mul_left Module.finrank_pos (factor.trans (Nat.mul_one _).symm)
    let : w.asIdeal.IsPrime := w.isPrime
    let : w.asIdeal.LiesOver I := (Ideal.liesOver_span_iff w.isPrime.ne_top
      (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hw)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx I w.asIdeal Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg I w.asIdeal Gal(K/ℚ)] at hef
    apply (place_tests K hp w hw).mpr
    exact ⟨Nat.eq_one_of_dvd_one ⟨_, hef.symm.trans (Nat.mul_comm _ _)⟩,
      Nat.eq_one_of_dvd_one ⟨_, hef.symm⟩⟩

/-- Each finite norm-fiber term used below really lies over the specified rational prime power. -/
theorem prime_power_norm_and_weight {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (Q : Ideal (𝓞 K)) (hQ : Q ∈ primesAtExponent K p k) :
    (Q ^ (k / Q.inertiaDeg ℤ)).absNorm = p ^ k ∧
      New.Tower.idealVonMangoldt K (Q ^ (k / Q.inertiaDeg ℤ)) =
        (Q.inertiaDeg ℤ : ℝ) * Real.log p := by
  let : Fact p.Prime := ⟨hp⟩
  let I := ratSpan p
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hprime, hlies⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K)).mp hmem
  let : Q.IsPrime := hprime
  let : Q.LiesOver I := hlies
  have hpos := Ideal.inertiaDeg_pos Q ℤ
  have ht : 0 < k / Q.inertiaDeg ℤ := Nat.div_pos (Nat.le_of_dvd hk hd) hpos
  have hnorm := Ideal.pow_inertiaDeg p Q
  constructor
  · rw [map_pow, ← hnorm, ← pow_mul, Nat.mul_div_cancel' hd]
  · rw [New.Tower.idealVonMangoldt_prime_pow K
      (hprime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hI Q)) ht, ← hnorm, Nat.cast_pow, Real.log_pow]

/-- Sum the recovered ideal weights over the contributing prime ideals of the native rational coefficient. -/
theorem prime_power_weight_sum {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (∑ Q ∈ primesAtExponent K p k, New.Tower.idealVonMangoldt K (Q ^ (k / Q.inertiaDeg ℤ))) =
      numberFieldMangoldt K (p ^ k) := by
  rw [numberFieldMangoldt_primePower K hp hk, residueDegreeMass, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun Q hQ ↦ (prime_power_norm_and_weight K hp hk Q hQ).2

open private idealPowerNorm_iff idealPowerNorm idealPowerNorm_isPrimePower from DedekindRationalLogDerivative

private theorem ideal_weight_support (I : Ideal (𝓞 K)) (hI : New.Tower.idealVonMangoldt K I ≠ 0) :
    ∃ (Q : Ideal (𝓞 K)) (t : ℕ), Q.IsMaximal ∧ 0 < t ∧ I = Q ^ t := by
  by_contra h
  exact hI (by rw [New.Tower.idealVonMangoldt, dite_eq_right h])

/-- The whole norm fiber in Liu's sums, with any real weight on the ideals. -/
theorem twisted_norm_fiber {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (χ : Ideal (𝓞 K) → ℝ) :
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = p ^ k),
      New.Tower.idealVonMangoldt K I * χ I) =
      ∑ Q ∈ primesAtExponent K p k, (Q.inertiaDeg ℤ : ℝ) * Real.log p *
        χ (Q ^ (k / Q.inertiaDeg ℤ)) := by
  classical
  let f (Q : Ideal (𝓞 K)) := Q ^ (k / Q.inertiaDeg ℤ)
  let S := primesAtExponent K p k
  let I₀ := ratSpan p
  let : Fact p.Prime := ⟨hp⟩
  let : I₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hI₀ : I₀ ≠ ⊥ := by simp [I₀, hp.ne_zero]
  have base (Q : Ideal (𝓞 K)) (hQ : Q ∈ S) :
      Q.IsMaximal ∧ 0 < k / Q.inertiaDeg ℤ := by
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hq, hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hI₀ (𝓞 K)).mp hmem
    let : Q.IsPrime := hq
    let : Q.LiesOver I₀ := hover
    exact ⟨hq.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hI₀ Q),
      Nat.div_pos (Nat.le_of_dvd hk hd) (Ideal.inertiaDeg_pos Q ℤ)⟩
  have inj : Set.InjOn f S := by
    intro Q hQ P hP heq
    obtain ⟨hm, _⟩ := base Q hQ
    obtain ⟨hm', ht'⟩ := base P hP
    apply hm.eq_of_le hm'.ne_top
    apply hm'.isPrime.le_of_pow_le (n := k / Q.inertiaDeg ℤ)
    change f Q ≤ P
    rw [heq]
    exact Ideal.pow_le_self ht'.ne'
  rw [finsum_cond_eq_sum_of_cond_iff (fun I : Ideal (𝓞 K) ↦ New.Tower.idealVonMangoldt K I * χ I)
    (p := fun I ↦ I ≠ ⊥ ∧ I.absNorm = p ^ k) (t := S.image f) ?_, Finset.sum_image inj]
  · exact sum_congr rfl fun Q hQ ↦
      congrArg (fun x ↦ x * χ (f Q)) (prime_power_norm_and_weight K hp hk Q hQ).2
  · intro I hnonzero
    constructor
    · rintro ⟨_, hnorm⟩
      obtain ⟨Q, t, hm, ht, rfl⟩ := ideal_weight_support K I (mul_ne_zero_iff.mp hnonzero).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hm.isPrime, New.Tower.isMaximal_ne_bot K hm⟩
      have hw : idealPowerNorm K (w,j) = p ^ k := by simpa [idealPowerNorm, w] using hnorm
      obtain ⟨hover, he⟩ := (idealPowerNorm_iff K w ⟨p,hp⟩ j k hk).mp hw
      change Q.inertiaDeg ℤ * (j + 1) = k at he
      let : Q.IsPrime := hm.isPrime
      have hQ : Q ∈ S := Finset.mem_filter.mpr
        ⟨(IsDedekindDomain.mem_primesOverFinset_iff hI₀ (𝓞 K)).mpr ⟨hm.isPrime, hover⟩,
          ⟨j+1, he.symm⟩⟩
      refine mem_image.mpr ⟨Q, hQ, ?_⟩
      dsimp only [f]
      rw [← he, Nat.mul_div_cancel_left _ (Ideal.inertiaDeg_pos Q ℤ)]
    · intro hx
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hx
      have hn := (prime_power_norm_and_weight K hp hk Q hQ).1
      exact ⟨fun h ↦ (pow_ne_zero k hp.ne_zero) (hn ▸ Ideal.absNorm_eq_zero_iff.mpr h), hn⟩

/-- The unweighted ideal norm sum agrees with the project coefficient at every positive prime power. -/
theorem ideal_norm_sum_eq_native {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = p ^ k), New.Tower.idealVonMangoldt K I) =
      numberFieldMangoldt K (p ^ k) := by
  simpa only [mul_one, numberFieldMangoldt_primePower K hp hk, residueDegreeMass, Nat.cast_sum, sum_mul]
    using twisted_norm_fiber K hp hk (fun _ ↦ 1)

/-- The actual Liu crossing coefficient retains the quadratic twist at every ideal power. -/
theorem crossWeight_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (δ : 𝓞 K) :
    New.Tower.crossWeight K δ (p ^ k) =
      ArithmeticFunction.vonMangoldt (p ^ k) - (Module.finrank ℚ K : ℝ)⁻¹ *
        ∑ Q ∈ primesAtExponent K p k, (Q.inertiaDeg ℤ : ℝ) * Real.log p *
          (New.Tower.quadChar δ (Q ^ (k / Q.inertiaDeg ℤ)) : ℝ) := by
  unfold New.Tower.crossWeight
  rw [twisted_norm_fiber K hp hk]

theorem twisted_norm_fiber_off_prime_powers {n : ℕ} (hn : ¬ IsPrimePow n) (χ : Ideal (𝓞 K) → ℝ) :
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = n),
      New.Tower.idealVonMangoldt K I * χ I) = 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff (fun I : Ideal (𝓞 K) ↦ New.Tower.idealVonMangoldt K I * χ I)
    (p := fun I ↦ I ≠ ⊥ ∧ I.absNorm = n) (t := ∅) ?_, sum_empty]
  intro I hI
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨_, hnorm⟩
  obtain ⟨Q, t, hm, ht, rfl⟩ := ideal_weight_support K I (mul_ne_zero_iff.mp hI).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hm.isPrime, New.Tower.isMaximal_ne_bot K hm⟩
  apply hn
  rw [← hnorm, map_pow]
  exact idealPowerNorm_isPrimePower K (w,j)

/-- On every rational index the absolute value of a bounded twist costs at most the untwisted coefficient. -/
theorem abs_twisted_norm_fiber_le (n : ℕ) (χ : Ideal (𝓞 K) → ℝ) (hχ : ∀ I, |χ I| ≤ 1) :
    |∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = n),
      New.Tower.idealVonMangoldt K I * χ I| ≤ numberFieldMangoldt K n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [twisted_norm_fiber K hp hk, numberFieldMangoldt_primePower K hp hk,
      residueDegreeMass, Nat.cast_sum, sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun Q _ ↦ ?_
    have hpos : 0 ≤ (Q.inertiaDeg ℤ : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hχ _)
  · rw [twisted_norm_fiber_off_prime_powers K hn, numberFieldMangoldt_off_primePowers K hn, abs_zero]

/-- Recover the native untwisted coefficient even at 0, 1 and non-prime powers. -/
theorem ideal_norm_sum_eq_native_all (n : ℕ) :
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = n), New.Tower.idealVonMangoldt K I) =
      numberFieldMangoldt K n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    exact ideal_norm_sum_eq_native K hp hk
  · rw [numberFieldMangoldt_off_primePowers K hn]
    simpa only [mul_one] using twisted_norm_fiber_off_prime_powers K hn (fun _ ↦ 1)

private theorem quad_prime_abs_le (δ : 𝓞 K) (P : Ideal (𝓞 K)) : |New.Tower.quadCharPrime δ P| ≤ 1 := by
  classical
  unfold New.Tower.quadCharPrime
  split_ifs <;> try norm_num
  simp only [quadraticCharFun]
  split_ifs <;> norm_num

theorem quadChar_abs_le_one (δ : 𝓞 K) (I : Ideal (𝓞 K)) :
    |(New.Tower.quadChar δ I : ℝ)| ≤ 1 := by
  classical
  have bound (s : Multiset (Ideal (𝓞 K))) : |(s.map (New.Tower.quadCharPrime δ)).prod| ≤ 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_mul (quad_prime_abs_le K δ a) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h : |New.Tower.quadChar δ I| ≤ 1 := by
    unfold New.Tower.quadChar
    split_ifs
    · norm_num
    · exact bound _
  exact_mod_cast h

/-- The crossing is a nonnegative von Mangoldt reading with a uniform upper bound. -/
theorem crossWeight_bounds (δ : 𝓞 K) (n : ℕ) :
    0 ≤ New.Tower.crossWeight K δ n ∧
      New.Tower.crossWeight K δ n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let S := ∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ I.absNorm = n),
    New.Tower.idealVonMangoldt K I * (New.Tower.quadChar δ I : ℝ)
  have hb : |S| ≤ d * ArithmeticFunction.vonMangoldt n :=
    (abs_twisted_norm_fiber_le K n _ (quadChar_abs_le_one K δ)).trans (numberFieldMangoldt_rational_majorant K n).2
  have h := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hd).le
  rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul, ← abs_of_pos (inv_pos.mpr hd), ← abs_mul] at h
  change 0 ≤ _ - d⁻¹ * S ∧ _ - d⁻¹ * S ≤ _
  obtain ⟨low,high⟩ := abs_le.mp h
  constructor <;> linarith

end
end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.placeSplit_iff_projectSplit
#print axioms FieldTarget.LiuStepFive.prime_power_norm_and_weight
#print axioms FieldTarget.LiuStepFive.prime_power_weight_sum
#print axioms FieldTarget.LiuStepFive.twisted_norm_fiber
#print axioms FieldTarget.LiuStepFive.ideal_norm_sum_eq_native
#print axioms FieldTarget.LiuStepFive.crossWeight_prime_power
#print axioms FieldTarget.LiuStepFive.twisted_norm_fiber_off_prime_powers
#print axioms FieldTarget.LiuStepFive.abs_twisted_norm_fiber_le
#print axioms FieldTarget.LiuStepFive.ideal_norm_sum_eq_native_all
#print axioms FieldTarget.LiuStepFive.quadChar_abs_le_one
#print axioms FieldTarget.LiuStepFive.crossWeight_bounds
