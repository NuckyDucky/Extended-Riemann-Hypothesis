import DedekindRelativeTwoCutoffArea

/-! The cumulative two-cutoff criterion can be stated using rational primes.
For every exponent above one half, the higher prime powers fit within the
same power bound on every prefix. -/

namespace RampPrimeWindow

open Finset

theorem cofinalWindowPrefixUpperBound_iff_of_prefix_error {a b : ℕ → ℝ}
    (hError : ∀ ε : ℝ, 0 < ε → ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ range (n + 1), a k) - (∑ k ∈ range (n + 1), b k)| ≤
        D * Real.exp ((1 / 2 + ε) * Real.log n)) :
    CofinalWindowPrefixUpperBound a ↔ CofinalWindowPrefixUpperBound b := by
  suffices transfer : ∀ {a b : ℕ → ℝ},
      (∀ ε : ℝ, 0 < ε → ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ range (n + 1), b k) - (∑ k ∈ range (n + 1), a k) ≤
          D * Real.exp ((1 / 2 + ε) * Real.log n)) →
      CofinalWindowPrefixUpperBound a → CofinalWindowPrefixUpperBound b by
    refine ⟨transfer (fun ε hε ↦ ?_), transfer (fun ε hε ↦ ?_)⟩
    · obtain ⟨D, hD, h⟩ := hError ε hε
      exact ⟨D, hD, fun n hn ↦ by
        have hLower := (abs_le.mp (h n hn)).1
        linarith only [hLower]⟩
    · obtain ⟨D, hD, h⟩ := hError ε hε
      exact ⟨D, hD, fun n hn ↦ (le_abs_self _).trans (h n hn)⟩
  intro a b h hBound ε hε
  obtain ⟨D, hD, hError⟩ := h ε hε
  obtain ⟨η, hη, C, hC, hWindows⟩ := hBound ε hε
  refine ⟨η, hη, C + D, by linarith, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hWindow⟩ := hWindows (max U₀ 0)
  refine ⟨U, (le_max_left _ _).trans hU, fun n hlo hhi ↦ ?_⟩
  have hOne : 1 ≤ ⌊Real.exp U⌋₊ := (Nat.le_floor_iff (Real.exp_pos U).le).2
    (by simpa only [Nat.cast_one] using Real.one_le_exp ((le_max_right _ _).trans hU))
  rw [add_mul]
  linarith only [hWindow n hlo hhi, hError n (hOne.trans hlo)]

theorem cofinalWindowPrefixUpperBound_iff_of_eventually_eq {a b : ℕ → ℝ} {N : ℕ}
    (h : ∀ n ≥ N, a n = b n) :
    CofinalWindowPrefixUpperBound a ↔ CofinalWindowPrefixUpperBound b := by
  apply cofinalWindowPrefixUpperBound_iff_of_prefix_error
  intro ε hε
  let D := ∑ k ∈ range N, |a k - b k|
  have hD : 0 ≤ D := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  refine ⟨D, hD, fun n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n + 1), |a k - b k| := abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ (range (n + 1)).filter (· < N), |a k - b k| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases hk : k < N
      · simp [hk]
      · simp [hk, h k (le_of_not_gt hk)]
    _ ≤ D := sum_le_sum_of_subset_of_nonneg
      (fun _ hk ↦ mem_range.mpr (mem_filter.mp hk).2) (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ D * Real.exp ((1 / 2 + ε) * Real.log n) :=
      le_mul_of_one_le_right hD (Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg hn')))

end RampPrimeWindow

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Finset NumberField Set RampPrimeWindow
open scoped Classical
open private relativeCoeff relativeCoeff_le relativePrimeScore_cast from DedekindRelativePrimeArea
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- All cumulative comparisons use the same prime-only score as the dyadic criterion. -/
def RelativeDedekindPrimePrefixUpperBound : Prop :=
  CofinalWindowPrefixUpperBound (relativeDedekindPrimeScore K L)

private theorem relativePrefix_error_term (θ : ℝ) (k : ℕ) :
    |numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k| =
      ‖LSeries.term (RationalPrimePowers.higherCoefficients (relativeCoeff K L)) (θ : ℂ) k‖ *
        (k : ℝ) ^ θ := by
  have hPrime := congrFun (relativePrimeScore_cast K L) k
  by_cases hp : k.Prime
  · simp [RationalPrimePowers.primeCoefficients, hp, relativeCoeff, ← Complex.ofReal_sub] at hPrime
    simp [hPrime, LSeries.norm_term_eq, RationalPrimePowers.higherCoefficients,
      RationalPrimePowers.higherSupport, hp]
  · have hScore : relativeDedekindPrimeScore K L k = 0 := by
      simpa [RationalPrimePowers.primeCoefficients, hp] using hPrime
    by_cases hk : IsPrimePow k
    · rw [hScore, sub_zero, LSeries.norm_term_eq]
      simp only [hk.ne_zero, ite_false, Complex.ofReal_re, RationalPrimePowers.higherCoefficients,
        RationalPrimePowers.higherSupport, mem_ofPred_eq, hk, hp, not_false_eq_true, and_self,
        indicator_of_mem, relativeCoeff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk.pos) _).ne').symm
    · simp [hScore, numberFieldMangoldt_off_primePowers K hk,
        numberFieldMangoldt_off_primePowers L hk, LSeries.norm_term_eq,
        RationalPrimePowers.higherCoefficients, RationalPrimePowers.higherSupport, hk]

/-- The absolute contribution from higher prime powers in the prefix. -/
private theorem relativeDedekindPrimePrefix_abs_error_sum {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ range (n + 1),
        |numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k|) ≤
        D * Real.exp (θ * Real.log n) := by
  let g (k : ℕ) :=
    ‖LSeries.term (RationalPrimePowers.higherCoefficients (relativeCoeff K L)) (θ : ℂ) k‖
  have hg : Summable g := RationalPrimePowers.correction_summable_norm
    (C := (Module.finrank ℚ K : ℝ) + Module.finrank ℚ L) (by positivity)
    (relativeCoeff_le K L) (by simpa only [Complex.ofReal_re] using hθ)
  let D := ∑' k : ℕ, g k
  refine ⟨D, tsum_nonneg (fun k ↦ norm_nonneg _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_le_iff.mp hn
  rw [mul_comm θ (Real.log n), ← Real.rpow_def_of_pos hn_pos]
  calc
    _ = ∑ k ∈ range (n + 1), g k * (k : ℝ) ^ θ :=
      sum_congr rfl (fun k _ ↦ relativePrefix_error_term K L θ k)
    _ ≤ ∑ k ∈ range (n + 1), g k * (n : ℝ) ^ θ := by
      apply sum_le_sum
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) hkn (by linarith)) (norm_nonneg _)
    _ ≤ D * (n : ℝ) ^ θ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hg.sum_le_tsum _ (fun k _ ↦ norm_nonneg _)) (by positivity)

/-- The full prefix and the prime-only prefix differ by at most a constant
times `n ^ θ` for all `θ > 1/2`, without a zero-location hypothesis. -/
theorem relativeDedekindPrimePrefix_error {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ range (n + 1), (numberFieldMangoldt K k - numberFieldMangoldt L k)) -
        (∑ k ∈ range (n + 1), relativeDedekindPrimeScore K L k)| ≤ D * Real.exp (θ * Real.log n) := by
  obtain ⟨D, hD, h⟩ := relativeDedekindPrimePrefix_abs_error_sum K L hθ
  refine ⟨D, hD, fun n hn ↦ ?_⟩
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h n hn)

theorem relativeDedekindPrimePrefix_iff :
    RelativeDedekindPrimePrefixUpperBound K L ↔ RelativeDedekindPrefixUpperBound K L := by
  apply cofinalWindowPrefixUpperBound_iff_of_prefix_error
  intro ε hε
  obtain ⟨D, hD, h⟩ := relativeDedekindPrimePrefix_error K L
    (show 1 / 2 < 1 / 2 + ε by linarith)
  exact ⟨D, hD, fun n hn ↦ by rw [abs_sub_comm]; exact h n hn⟩

/-- Primes outside both discriminants. Omitting the other primes changes
every prefix by at most a fixed constant. -/
def relativeGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ discr K ∧ ¬ (p : ℤ) ∣ discr L

def relativeGoodPrimeScore (p : ℕ) : ℝ :=
  if relativeGoodPrime K L p then relativeDedekindPrimeScore K L p else 0

private theorem not_dvd_discr_of_natAbs_lt (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hF : (discr F).natAbs < p) : ¬ (p : ℤ) ∣ discr F := by
  intro h
  have hd : p ∣ (discr F).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  exact hF.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hd)

private theorem relativeGoodPrimeScore_eq_of_discr_lt {p : ℕ}
    (hp : max (discr K).natAbs (discr L).natAbs < p) :
    relativeGoodPrimeScore K L p = relativeDedekindPrimeScore K L p := by
  by_cases hPrime : p.Prime
  · have hK := not_dvd_discr_of_natAbs_lt K ((le_max_left _ _).trans_lt hp)
    have hL := not_dvd_discr_of_natAbs_lt L ((le_max_right _ _).trans_lt hp)
    simp [relativeGoodPrimeScore, relativeGoodPrime, hPrime, hK, hL]
  · simp [relativeGoodPrimeScore, relativeGoodPrime, hPrime, relativeDedekindPrimeScore,
      dedekindPrimeScore_nonprime K hPrime, dedekindPrimeScore_nonprime L hPrime]

theorem relativeGoodPrimePrefix_iff :
    CofinalWindowPrefixUpperBound (relativeGoodPrimeScore K L) ↔
      RelativeDedekindPrefixUpperBound K L := by
  rw [← relativeDedekindPrimePrefix_iff K L]
  exact cofinalWindowPrefixUpperBound_iff_of_eventually_eq
    (N := max (discr K).natAbs (discr L).natAbs + 1)
    (fun _ hp ↦ relativeGoodPrimeScore_eq_of_discr_lt K L (Nat.lt_of_succ_le hp))

/-- Higher powers and primes dividing either discriminant contribute at
most `D * n ^ θ` in absolute mass, even before taking the signed sum. -/
theorem relativeGoodPrimePrefix_abs_error_sum {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ range (n + 1),
        |numberFieldMangoldt K k - numberFieldMangoldt L k - relativeGoodPrimeScore K L k|) ≤
        D * Real.exp (θ * Real.log n) := by
  obtain ⟨C, hC, hHigher⟩ := relativeDedekindPrimePrefix_abs_error_sum K L hθ
  let N := max (discr K).natAbs (discr L).natAbs + 1
  let e (k : ℕ) := |relativeDedekindPrimeScore K L k - relativeGoodPrimeScore K L k|
  let R := ∑ k ∈ range N, e k
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C + R, add_nonneg hC hR, fun n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRamified : ∑ k ∈ range (n + 1), e k ≤ R := by
    calc
      _ = ∑ k ∈ (range (n + 1)).filter (· < N), e k := by
        rw [sum_filter]
        apply sum_congr rfl
        intro k _
        by_cases hk : k < N
        · simp only [hk, ite_true]
        · have hEq := relativeGoodPrimeScore_eq_of_discr_lt K L (Nat.lt_of_succ_le (not_lt.mp hk))
          simp [hk, e, hEq]
      _ ≤ R := sum_le_sum_of_subset_of_nonneg
        (fun _ hk ↦ mem_range.mpr (mem_filter.mp hk).2) (fun _ _ _ ↦ abs_nonneg _)
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        (|numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k| + e k) :=
      sum_le_sum fun k _ ↦ by
        dsimp only [e]
        convert abs_add_le (numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k)
          (relativeDedekindPrimeScore K L k - relativeGoodPrimeScore K L k) using 2
        ring
    _ ≤ C * Real.exp (θ * Real.log n) + R := by
      rw [sum_add_distrib]
      exact add_le_add (hHigher n hn) hRamified
    _ ≤ (C + R) * Real.exp (θ * Real.log n) := by
      rw [add_mul]
      have hθ0 : 0 ≤ θ := by linarith
      exact add_le_add le_rfl (le_mul_of_one_le_right hR
        (Real.one_le_exp (mul_nonneg hθ0 (Real.log_nonneg hn'))))

/-- The completely split primes of the lower field which are unramified
in both fields, through the integer cutoff `n` inclusive. -/
def relativeGoodSplitPrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p ↦ relativeGoodPrime K L p ∧ rationalPrimeSplitsCompletely K p)

def relativeGoodNonsplitPrimes (n : ℕ) : Finset ℕ :=
  (relativeGoodSplitPrimes K L n).filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L p)

/-- The exact cumulative nonsplit excess asked for by the two-cutoff proof. -/
theorem relativeGoodPrimePrefix_eq_nonsplit [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (n : ℕ) :
    (∑ p ∈ range (n + 1), relativeGoodPrimeScore K L p) =
      (Module.finrank ℚ L : ℝ) *
        (∑ p ∈ relativeGoodNonsplitPrimes K L n, Real.log p) -
      ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) *
        (∑ p ∈ relativeGoodSplitPrimes K L n, Real.log p) := by
  simp only [relativeGoodNonsplitPrimes, relativeGoodSplitPrimes, filter_filter, sum_filter,
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : relativeGoodPrime K L p
  · rw [relativeGoodPrimeScore, ite_eq_left h,
      relativeDedekindPrimeScore_of_splitTower K L h.1 h.2.1 h.2.2]
    by_cases hK : rationalPrimeSplitsCompletely K p <;>
      by_cases hL : rationalPrimeSplitsCompletely L p <;> simp [h, hK, hL] <;> ring
  · simp [relativeGoodPrimeScore, h]

/-- Divisibility of a positive integer by the selected prime product to
order `r` turns a bound on its logarithmic size into a prefix bound. -/
theorem relativeGoodPrimePrefix_le_of_product_dvd [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (n : ℕ) {r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    (hDiv : (∏ p ∈ relativeGoodNonsplitPrimes K L n, p) ^ r ∣ N) :
    (∑ p ∈ range (n + 1), relativeGoodPrimeScore K L p) ≤
      (Module.finrank ℚ L : ℝ) * (Real.log N / r) -
        ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) *
          (∑ p ∈ relativeGoodSplitPrimes K L n, Real.log p) := by
  let S := relativeGoodNonsplitPrimes K L n
  let P : ℕ := ∏ p ∈ S, p
  have hp := fun p (h : p ∈ S) ↦ (mem_filter.mp (mem_filter.mp h).1).2.1.1
  have hP : 0 < P := Finset.prod_pos (fun p h ↦ (hp p h).pos)
  have hLog : Real.log P = ∑ p ∈ S, Real.log p := by
    rw [show (P : ℝ) = ∏ p ∈ S, (p : ℝ) by push_cast [P]; rfl, Real.log_prod]
    exact fun p h ↦ Nat.cast_ne_zero.mpr (hp p h).ne_zero
  have hLogN : (r : ℝ) * Real.log P ≤ Real.log N := by
    rw [← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.pow_pos hP) (by exact_mod_cast Nat.le_of_dvd hN hDiv)
  rw [relativeGoodPrimePrefix_eq_nonsplit]
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hLog]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr (by simpa only [mul_comm] using hLogN)

theorem dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prime_prefix_upper_bounds
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      StripZerosOnLine χ.LFunction)
    (hPrefix : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
      ¬ IsAbelianGalois ℚ E →
      RelativeDedekindPrimePrefixUpperBound
        (IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))) E) :
    DedekindZetaRH K := by
  apply dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prefix_upper_bounds K hD
  intro E _ _ _ hNonabelian
  exact (relativeDedekindPrimePrefix_iff _ _).mp (hPrefix E hNonabelian)

theorem dedekindZetaRH_of_dirichlet_and_nonabelian_good_prime_prefix_upper_bounds
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      StripZerosOnLine χ.LFunction)
    (hPrefix : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
      ¬ IsAbelianGalois ℚ E → CofinalWindowPrefixUpperBound
        (relativeGoodPrimeScore (IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))) E)) :
    DedekindZetaRH K := by
  apply dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prefix_upper_bounds K hD
  intro E _ _ _ hNonabelian
  exact (relativeGoodPrimePrefix_iff _ _).mp (hPrefix E hNonabelian)

#print axioms cofinalWindowPrefixUpperBound_iff_of_prefix_error
#print axioms cofinalWindowPrefixUpperBound_iff_of_eventually_eq
#print axioms relativeDedekindPrimePrefix_error
#print axioms relativeDedekindPrimePrefix_iff
#print axioms relativeGoodPrimePrefix_iff
#print axioms relativeGoodPrimePrefix_abs_error_sum
#print axioms relativeGoodPrimePrefix_eq_nonsplit
#print axioms relativeGoodPrimePrefix_le_of_product_dvd
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prime_prefix_upper_bounds
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_good_prime_prefix_upper_bounds

end
end FieldTarget
