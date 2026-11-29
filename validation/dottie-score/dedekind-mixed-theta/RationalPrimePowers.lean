import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-! Absolute convergence and holomorphy of the higher prime-power part of a Dirichlet series. -/

namespace RationalPrimePowers

open ArithmeticFunction LSeries Set

noncomputable section

/-- The integer indices that are prime powers of exponent at least two. -/
def higherSupport : Set ℕ := {n | IsPrimePow n ∧ ¬ n.Prime}

/-- Keep the coefficients at rational prime powers of exponent at least two. -/
def higherCoefficients (b : ℕ → ℂ) : ℕ → ℂ := higherSupport.indicator b

/-- The Dirichlet series formed from the higher prime powers. -/
def correction (b : ℕ → ℂ) : ℂ → ℂ := LSeries (higherCoefficients b)

/-- Keep only the coefficients at rational primes. -/
def primeCoefficients (b : ℕ → ℂ) : ℕ → ℂ := {n : ℕ | n.Prime}.indicator b

private theorem exists_index (n : higherSupport) :
    ∃ pk : Nat.Primes × ℕ, pk.1.val ^ (pk.2 + 2) = n.val := by
  obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff n.val).mp n.property.1
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hk₁ : k = 1 := by omega
    apply n.property.2
    rwa [← heq, hk₁, pow_one]
  exact ⟨(⟨p, hp⟩, k - 2), by simpa [Nat.sub_add_cancel hk₂] using heq⟩

private def index (n : higherSupport) : Nat.Primes × ℕ := (exists_index n).choose

private theorem index_spec (n : higherSupport) :
    (index n).1.val ^ ((index n).2 + 2) = n.val := (exists_index n).choose_spec

private theorem index_injective : Function.Injective index := by
  intro n m h
  apply Subtype.ext
  exact (index_spec n).symm.trans (h ▸ index_spec m)

private def majorant (C θ : ℝ) (pk : Nat.Primes × ℕ) : ℝ :=
  C * (Real.log pk.1.val / (pk.1.val : ℝ) ^ (2 * θ)) * ((2 : ℝ) ^ (-θ)) ^ pk.2

private theorem majorant_summable {C θ : ℝ} (hC : 0 ≤ C) (hθ : 1 / 2 < θ) :
    Summable (majorant C θ) := by
  let r := (2 : ℝ) ^ (-θ)
  let u (p : Nat.Primes) := C * (Real.log p.val / (p.val : ℝ) ^ (2 * θ))
  have hlog (p : Nat.Primes) : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hu_nonneg (p : Nat.Primes) : 0 ≤ u p :=
    mul_nonneg hC (div_nonneg (hlog p) (Real.rpow_nonneg p.val.cast_nonneg _))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := by
    simpa [r] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show -θ < 0 by linarith)
  have hu : Summable u := by
    have hs₂ : 1 < (((2 * θ : ℝ) : ℂ)).re := by
      simp only [Complex.ofReal_re]
      linarith
    have h := (LSeriesSummable_vonMangoldt (s := ((2 * θ : ℝ) : ℂ)) hs₂).norm
    have hp := (h.mul_left C).comp_injective
      (show Function.Injective (fun p : Nat.Primes ↦ p.val) from Subtype.coe_injective)
    refine hp.congr fun p ↦ ?_
    simp [u, norm_term_eq, p.property.ne_zero, vonMangoldt_apply_prime p.property,
      Real.norm_eq_abs, abs_of_nonneg (hlog p)]
  change Summable (fun pk : Nat.Primes × ℕ ↦ u pk.1 * r ^ pk.2)
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  apply (summable_prod_of_nonneg
    (f := fun pk ↦ u pk.1 * r ^ pk.2) (fun pk ↦ mul_nonneg (hu_nonneg pk.1) (pow_nonneg hr₀ _))).2
  refine ⟨fun p ↦ hgeom.mul_left (u p), ?_⟩
  simpa only [hgeom.tsum_mul_left] using hu.mul_right (∑' k : ℕ, r ^ k)

private theorem norm_div_pow_le_majorant {b : ℕ → ℂ} {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 1 / 2 < θ)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖b (p ^ k)‖ ≤ C * Real.log p)
    (n : higherSupport) : ‖b n.val‖ / (n.val : ℝ) ^ θ ≤ majorant C θ (index n) := by
  rcases hpk : index n with ⟨p, k⟩
  have heq : p.val ^ (k + 2) = n.val := by simpa only [hpk] using index_spec n
  have hq : (p.val : ℝ) ^ (-θ) ≤ (2 : ℝ) ^ (-θ) := by
    have hp₂ : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    rw [Real.rpow_neg p.val.cast_nonneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp₂ (by linarith))
  have hbpk : ‖b n.val‖ ≤ C * Real.log p.val := by
    rw [← heq]
    exact hb p.val p.property (k + 2) (by omega)
  have hlog : 0 ≤ Real.log (p.val : ℝ) := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  calc
    ‖b n.val‖ / (n.val : ℝ) ^ θ ≤ C * (Real.log p.val / (n.val : ℝ) ^ θ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbpk (by positivity)
    _ = C * (Real.log p.val / (p.val : ℝ) ^ (2 * θ)) * ((p.val : ℝ) ^ (-θ)) ^ k := by
      rw [← heq, Nat.cast_pow, ← Real.rpow_natCast_mul p.val.cast_nonneg,
        show ((k + 2 : ℕ) : ℝ) * θ = 2 * θ + θ * k by push_cast; ring,
        Real.rpow_add (by exact_mod_cast p.property.pos),
        Real.rpow_mul_natCast p.val.cast_nonneg, Real.rpow_neg p.val.cast_nonneg, inv_pow]
      rw [← div_div, div_eq_mul_inv
        (Real.log (p.val : ℝ) / (p.val : ℝ) ^ (2 * θ)) (((p.val : ℝ) ^ θ) ^ k), ← mul_assoc]
    _ ≤ majorant C θ (p, k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _)
        (mul_nonneg hC (div_nonneg hlog (by positivity)))

/-- A uniform multiple of `log p` on each prime power gives absolute summability
on any vertical line to the right of `1/2`. -/
theorem correction_summable_norm {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖b (p ^ k)‖ ≤ C * Real.log p)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ ↦ ‖term (higherCoefficients b) s n‖) := by
  let weight (n : ℕ) := ‖b n‖ / (n : ℝ) ^ s.re
  have hmajor : Summable (fun n : higherSupport ↦ majorant C s.re (index n)) :=
    (majorant_summable hC hs).comp_injective index_injective
  have hsub : Summable (fun n : higherSupport ↦ weight n.val) := by
    refine hmajor.of_nonneg_of_le (fun n ↦ ?_) (norm_div_pow_le_majorant hC hs hb)
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg n.val.cast_nonneg _)
  have hind : Summable (higherSupport.indicator weight) := summable_subtype_iff_indicator.mp hsub
  refine hind.congr fun n ↦ ?_
  rw [norm_term_eq]
  by_cases hn : n ∈ higherSupport
  · have hn₀ : n ≠ 0 := hn.1.ne_zero
    simp only [higherCoefficients, indicator_of_mem hn, ite_eq_right hn₀, weight]
  · simp only [higherCoefficients, indicator_of_notMem hn, norm_zero, zero_div, ite_self]

theorem correction_summable {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖b (p ^ k)‖ ≤ C * Real.log p)
    {s : ℂ} (hs : 1 / 2 < s.re) : LSeriesSummable (higherCoefficients b) s :=
  (correction_summable_norm hC hb hs).of_norm

/-- The higher prime-power correction is holomorphic on `Re s > 1/2`. -/
theorem correction_analyticOnNhd {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖b (p ^ k)‖ ≤ C * Real.log p) :
    AnalyticOnNhd ℂ (correction b) {s : ℂ | 1 / 2 < s.re} := by
  have ha : abscissaOfAbsConv (higherCoefficients b) ≤ ((1 / 2 : ℝ) : EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs ↦
      correction_summable hC hb (by simpa only [Complex.ofReal_re] using hs)
  exact (LSeries_analyticOnNhd (higherCoefficients b)).mono fun s hs ↦
    ha.trans_lt (by exact_mod_cast (show (1 / 2 : ℝ) < s.re from hs))

private theorem sub_higherCoefficients {b : ℕ → ℂ} (hSupport : ∀ n : ℕ, ¬ IsPrimePow n → b n = 0) :
    b - higherCoefficients b = primeCoefficients b := by
  ext n
  by_cases hp : n.Prime
  · simp [higherCoefficients, primeCoefficients, higherSupport, hp]
  · by_cases hpow : IsPrimePow n
    · simp [higherCoefficients, primeCoefficients, higherSupport, hp, hpow]
    · simp [higherCoefficients, primeCoefficients, higherSupport, hp, hpow, hSupport n hpow]

/-- For prime-power supported coefficients, subtracting the correction leaves
the signed Dirichlet series supported at rational primes. -/
theorem prime_hasSum_sub_correction {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖b (p ^ k)‖ ≤ C * Real.log p)
    (hSupport : ∀ n : ℕ, ¬ IsPrimePow n → b n = 0)
    {s F : ℂ} (hs : 1 / 2 < s.re) (hFull : LSeriesHasSum b s F) :
    LSeriesHasSum (primeCoefficients b) s (F - correction b s) := by
  unfold correction
  have hHigher := (correction_summable hC hb hs).LSeriesHasSum
  simpa only [sub_higherCoefficients hSupport] using hFull.sub hHigher

#print axioms correction_summable_norm
#print axioms correction_summable
#print axioms correction_analyticOnNhd
#print axioms prime_hasSum_sub_correction

end
end RationalPrimePowers
