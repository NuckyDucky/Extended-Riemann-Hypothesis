import GaussianQuotientCells
import GaussianRelativeRiesz
import LiuCutoffTelescope
import DedekindRelativeRampArea
import FactorialTwoCutoffIndex
import HistoricalRelativePrimeError

/-! Integer readings of the historical Liu potential in the absolute and
relative Dedekind receivers. The integer-step calculation in CylinderLiuCutoff
applies to arbitrary von Mangoldt weights. The absolute receiver counts only
rational primes. The full relative ramp also counts higher prime powers. -/

namespace FieldTarget
open Finset NumberField RampPrimeWindow ERH.ExternalResearch DyadicPrimeWindow
open scoped Classical NumberField ArithmeticFunction.vonMangoldt

noncomputable section

/-- Recover a sharp prefix from successive integer readings, using the same center twice. -/
def historicalCutoffPrefix (f : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) *
    (normalizedCenteredRamp f c ((n + 1 : ℕ) : ℝ) - normalizedCenteredRamp f c n)

theorem historicalCutoffPrefix_eq (f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    historicalCutoffPrefix f c n = ∑ j ∈ range (n + 1), Λ j * f j := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [historicalCutoffPrefix]
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsR : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let w (m j : ℕ) : ℝ := max (1 / (j : ℝ) - 1 / (m : ℝ)) 0
  have read (m : ℕ) (hm : 0 < m) :
      normalizedCenteredRamp f c m = (∑ j ∈ range (m + 1), Λ j * f j * w m j) - c := by
    simpa only [Nat.floor_natCast, w] using normalizedCenteredRamp_eq_sum f c (Nat.cast_pos.mpr hm)
  have step (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
      w (n + 1) j - w n j = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hjR (Nat.cast_le.mpr hjn)
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hjR
      (Nat.cast_le.mpr (hjn.trans (Nat.le_succ n)))
    dsimp only [w]
    rw [max_eq_left (sub_nonneg.mpr h₂), max_eq_left (sub_nonneg.mpr h₁)]
    push_cast at hsR ⊢
    field_simp
    ring
  have hself : w (n + 1) (n + 1) = 0 := by simp [w]
  rw [historicalCutoffPrefix, read _ (Nat.succ_pos n), read _ hn, sum_range_succ, hself,
    mul_zero, add_zero, sub_sub_sub_cancel_right, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hz : j = 0
  · simp [hz]
  · rw [← mul_sub, step j (Nat.pos_of_ne_zero hz) (Nat.le_of_lt_succ (mem_range.mp hj))]
    field_simp

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- Degree-one residue mass at primes, with the prime-power correction kept out of this weight. -/
def primeMassRampWeight (n : ℕ) : ℝ :=
  if n.Prime then (residueDegreeMass K n 1 : ℝ) else 0

theorem primeMassRampWeight_coeff (n : ℕ) :
    Λ n * primeMassRampWeight K n = if n.Prime then numberFieldMangoldt K n else 0 := by
  by_cases hp : n.Prime
  · rw [primeMassRampWeight, ite_eq_left hp, ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    simpa only [pow_one, mul_comm] using
      (numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one).symm
  · simp [primeMassRampWeight, hp]

theorem backward_prefix_eq_cutoff (c : ℝ) (n : ℕ) :
    signedPrefix (allFieldGaussianCoeff K) n =
      (n : ℝ) - historicalCutoffPrefix (primeMassRampWeight K) c n := by
  rw [backward_centered_prefix, historicalCutoffPrefix_eq, sum_filter]
  simp only [primeMassRampWeight_coeff]

theorem backward_relative_prime_prefix (n : ℕ) :
    signedPrefix (allFieldGaussianCoeff L) n - signedPrefix (allFieldGaussianCoeff K) n =
      ∑ p ∈ range (n + 1), relativeDedekindPrimeScore K L p := by
  rw [backward_centered_prefix, backward_centered_prefix, sub_sub_sub_cancel_left,
    sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · have hK := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
    have hL := numberFieldMangoldt_primePower L hp (k := 1) Nat.zero_lt_one
    simp only [ite_eq_left hp, relativeDedekindPrimeScore_at_prime K L hp, pow_one] at *
    rw [hK, hL, sub_mul]
  · simp [hp, relativeDedekindPrimeScore, dedekindPrimeScore_nonprime]

theorem backward_relative_full_cutoff (c : ℝ) (n : ℕ) :
    historicalCutoffPrefix (fun j ↦ -relativeRampWeight K L j) c n =
      (signedPrefix (allFieldGaussianCoeff L) n - signedPrefix (allFieldGaussianCoeff K) n) +
      ∑ j ∈ (range (n + 1)).filter (fun j ↦ ¬j.Prime),
        (numberFieldMangoldt K j - numberFieldMangoldt L j) := by
  rw [historicalCutoffPrefix_eq, backward_centered_prefix, backward_centered_prefix,
    sub_sub_sub_cancel_left, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := relative_mangoldt_residue_identity K L j
  change numberFieldMangoldt L j - numberFieldMangoldt K j = Λ j * relativeRampWeight K L j at h
  rw [mul_neg, ← h]
  by_cases hp : j.Prime <;> simp [hp]

/-- Uniform cost of recovering the prime-only relative prefix from a full
Liu reading. The historical estimate holds for every exponent above one half. -/
theorem backward_relative_cutoff_power_error {σ : ℝ} (hσ : 1/2 < σ) (c : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |historicalCutoffPrefix (fun j ↦ -relativeRampWeight K L j) c n -
        (signedPrefix (allFieldGaussianCoeff L) n - signedPrefix (allFieldGaussianCoeff K) n)| ≤
        C * Real.exp (σ * Real.log n) := by
  obtain ⟨C, hC, h⟩ := HistoricalRelativePrimeError.relativeDedekindPrimePrefix_error K L hσ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  rw [historicalCutoffPrefix_eq, backward_relative_prime_prefix]
  have coeff (j : ℕ) : Λ j * -relativeRampWeight K L j =
      numberFieldMangoldt K j - numberFieldMangoldt L j := by
    have hrel := relative_mangoldt_residue_identity K L j
    change numberFieldMangoldt L j - numberFieldMangoldt K j = Λ j * relativeRampWeight K L j at hrel
    rw [mul_neg, ← hrel, neg_sub]
  simpa only [coeff] using h n hn

/-- The positive L-minus-K Riesz reading has center γK - γL. -/
theorem backward_relative_riesz_cutoff {x : ℝ} (hx : 0 < x) (γK γL : ℝ) :
    normalizedCenteredRamp (relativeRampWeight K L) (γK - γL) x =
      ((∑ n ∈ range (⌊x⌋₊ + 1), numberFieldMangoldt L n * max (1/(n:ℝ)-1/x) 0) -
        Real.log x + 1 + γL) -
      ((∑ n ∈ range (⌊x⌋₊ + 1), numberFieldMangoldt K n * max (1/(n:ℝ)-1/x) 0) -
        Real.log x + 1 + γK) := by
  rw [normalizedCenteredRamp_eq_sum _ _ hx, relative_riesz_residue_identity]
  unfold relativeRampWeight
  ring

/-- The same integer baseline cancels when the quotient-index formula is
compared to the two absolute sharp prime readings. -/
theorem backward_quotient_log_eq_cutoff (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m) (c : ℝ) :
    Real.log (factorialCellIndex (minpoly ℤ θ) m : ℝ) =
      historicalCutoffPrefix (primeMassRampWeight K) c m -
        historicalCutoffPrefix (primeMassRampWeight K) c (m / 2) := by
  have h := backward_historical_quotient_cell K θ hθ hm hm4
  rw [backward_prefix_eq_cutoff K c, backward_prefix_eq_cutoff K c,
    Nat.cast_sub (Nat.div_le_self m 2)] at h
  linarith only [h]

/-- Exact growth obligation for the differences of prime readings, including early cells. -/
theorem backward_cutoff_cell_power_iff (c : ℝ) :
    SquareRootDyadicUpper (allFieldGaussianCoeff K) ↔
      ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C ≥ (0 : ℝ), ∀ m : ℕ,
        ((m - m/2 : ℕ) : ℝ) - C * (m : ℝ) ^ (1/2 + ε) ≤
          historicalCutoffPrefix (primeMassRampWeight K) c m -
            historicalCutoffPrefix (primeMassRampWeight K) c (m/2) := by
  unfold SquareRootDyadicUpper
  simp_rw [backward_prefix_eq_cutoff K c, Nat.cast_sub (Nat.div_le_self _ 2)]
  constructor <;> intro h ε hε hε'
  all_goals
    obtain ⟨C, hC, hM⟩ := h ε hε hε'
    exact ⟨C, hC, fun m ↦ by linarith only [hM m]⟩

/-- The finite-window route only needs a lower bound on the sharp prime mass
through its finite endpoint N. The existing signed tail stays in the receiver. -/
theorem backward_cutoff_window_iff (c : ℝ) :
    BackwardPrefixWindowBudget K ↔
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
        ∃ (N : ℕ) (A : ℕ → ℝ),
          (∀ n ≤ N, (n : ℝ) - A n ≤ historicalCutoffPrefix (primeMassRampWeight K) c n) ∧
          windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U ≤ Real.exp (κ*U) := by
  unfold BackwardPrefixWindowBudget
  have h (n : ℕ) (a : ℝ) : signedPrefix (allFieldGaussianCoeff K) n ≤ a ↔
      (n : ℝ) - a ≤ historicalCutoffPrefix (primeMassRampWeight K) c n := by
    rw [backward_prefix_eq_cutoff K c]
    constructor <;> intro hn <;> linarith only [hn]
  simp_rw [h]

/-- Layer i carries one copy of each prime whose degree-one residue mass exceeds i. -/
def residueCutoffLayer (x : ℝ) (i : ℕ) : Finset ℕ :=
  (range (⌊2*x⌋₊ + 1)).filter (fun p ↦ p.Prime ∧ i < residueDegreeMass K p 1)

theorem backward_twoCutoffRamp_eq_layers {x : ℝ} (hx : 0 ≤ x) :
    twoCutoffRamp (primeMassRampWeight K) x =
      ∑ i ∈ range (Module.finrank ℚ K), twoCutoffPrimeMass (residueCutoffLayer K x i) x := by
  rw [twoCutoffRamp_eq_sum _ hx]
  simp only [twoCutoffPrimeMass, residueCutoffLayer, sum_filter]
  rw [sum_comm (s := range (Module.finrank ℚ K))]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · have hb := residueDegreeMass_le_finrank K hp (k := 1)
    have hset : (range (Module.finrank ℚ K)).filter (fun i ↦ i < residueDegreeMass K p 1) =
        range (residueDegreeMass K p 1) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp only [primeMassRampWeight, hp, ↓reduceIte, true_and, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [← sum_filter, hset, sum_const, card_range, nsmul_eq_mul]
    ring
  · simp [primeMassRampWeight, hp]

/-- A selector of one retains every prime in each residue layer. -/
def residueCutoffIndexReading (x : ℝ) : ℝ :=
  ∑ i ∈ range (Module.finrank ℚ K),
    Real.log (factorialTwoCutoffIndex (residueCutoffLayer K x i) 1 ⌊x/2⌋₊ x) /
      (2 * (⌊x/2⌋₊ : ℝ))

theorem backward_twoCutoffIndex_rounding {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ twoCutoffRamp (primeMassRampWeight K) x - residueCutoffIndexReading K x ∧
      twoCutoffRamp (primeMassRampWeight K) x - residueCutoffIndexReading K x ≤
        5 * (Module.finrank ℚ K : ℝ) * Real.log (2*x) := by
  have layer (i : ℕ) := by
    let s := residueCutoffLayer K x i
    have hp (p : ℕ) (h : p ∈ s) : p.Prime := (mem_filter.mp h).2.1
    have hsel : s.filter (fun p ↦ ¬ p ∣ 1) = s := by
      ext p
      simp only [mem_filter]
      exact and_iff_left_of_imp (fun h ↦ (hp p h).not_dvd_one)
    have h := factorialTwoCutoffIndex_normalized_rounding s hp 1 hx (filter_subset _ _)
    dsimp only at h
    rw [hsel] at h
    exact h
  rw [backward_twoCutoffRamp_eq_layers K (by linarith), residueCutoffIndexReading, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun i _ ↦ (layer i).1
  · calc
      _ ≤ ∑ _i ∈ range (Module.finrank ℚ K), 5 * Real.log (2*x) :=
        sum_le_sum fun i _ ↦ (layer i).2
      _ = _ := by
        simp [nsmul_eq_mul]
        ring

/-- Finite endpoint correction for the accumulated index rounding. Both the
base and terminal readings retain the same center. -/
theorem backward_dyadic_index_enclosure {x : ℝ} (hx : 2 ≤ x) (N : ℕ) (c : ℝ) :
    let y (j : ℕ) := (2 : ℝ)^j * x
    let err := normalizedCenteredRamp (primeMassRampWeight K) c (y N) -
      normalizedCenteredRamp (primeMassRampWeight K) c x -
      ∑ j ∈ range N, residueCutoffIndexReading K (y j) / y j
    0 ≤ err ∧ err ≤ 5 * (Module.finrank ℚ K : ℝ) *
      (2 * Real.log (4*x) / x - 2 * Real.log (4*y N) / y N) := by
  dsimp only
  have hx0 : 0 < x := by linarith
  rw [← twoCutoffRamp_dyadic_sum _ c hx0 N, ← sum_sub_distrib, ← sum_dyadic_log_div x hx0 N,
    mul_sum]
  have hy (j : ℕ) : 2 ≤ (2 : ℝ)^j * x :=
    hx.trans (le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  constructor
  · apply sum_nonneg
    intro j _
    rw [← sub_div]
    exact div_nonneg (backward_twoCutoffIndex_rounding K (hy j)).1 (by positivity)
  · apply sum_le_sum
    intro j _
    rw [← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (backward_twoCutoffIndex_rounding K (hy j)).2 (by positivity)

end
end FieldTarget

#print axioms FieldTarget.historicalCutoffPrefix_eq
#print axioms FieldTarget.primeMassRampWeight_coeff
#print axioms FieldTarget.backward_prefix_eq_cutoff
#print axioms FieldTarget.backward_relative_prime_prefix
#print axioms FieldTarget.backward_relative_full_cutoff
#print axioms FieldTarget.backward_relative_cutoff_power_error
#print axioms FieldTarget.backward_relative_riesz_cutoff
#print axioms FieldTarget.backward_quotient_log_eq_cutoff
#print axioms FieldTarget.backward_cutoff_cell_power_iff
#print axioms FieldTarget.backward_cutoff_window_iff
#print axioms RampPrimeWindow.nestedGcdIndex_factorization
#print axioms RampPrimeWindow.factorialTwoCutoffIndex_normalized_rounding
#print axioms FieldTarget.backward_twoCutoffRamp_eq_layers
#print axioms FieldTarget.backward_twoCutoffIndex_rounding
#print axioms FieldTarget.backward_dyadic_index_enclosure
