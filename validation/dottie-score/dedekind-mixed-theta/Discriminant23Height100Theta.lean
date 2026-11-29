import Discriminant23Height100Heat
import Discriminant23GaussTheta
import Discriminant23ClassMellinExactPanel

namespace FieldTarget

open Complex Finset

noncomputable section

set_option exponentiation.threshold 1024

private def principalCoefficients : Array ℕ := #[
  0, 2, 0, 0, 2, 0, 4, 0, 4, 2, 0, 0, 4, 0, 0, 0,
  2, 0, 4, 0, 0, 0, 0, 2, 4, 2, 4, 4, 0, 0, 0, 0,
  4, 0, 0, 0, 6, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
  8, 2, 0, 0, 4, 0, 4, 0, 0, 0, 4, 4, 0, 0, 4, 0,
  6, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0,
  0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 4, 4, 0,
  8, 0, 0, 0, 2, 4, 0, 0, 4, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 4, 4, 0, 0, 0, 2, 0, 4, 4, 0, 0, 0,
  4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 4, 0,
  10, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 8, 0, 4, 0, 0, 4, 0, 2, 0, 0, 0, 4, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 4, 0, 0, 0,
  8, 0, 0, 0, 2, 0, 0, 0, 4
]

private def otherCoefficients : Array ℕ := #[
  0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 4, 2, 0, 0,
  4, 0, 4, 0, 0, 0, 0, 0, 6, 0, 2, 2, 0, 2, 0, 2,
  4, 0, 0, 0, 6, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2,
  6, 0, 2, 0, 4, 0, 6, 0, 0, 0, 2, 0, 0, 0, 2, 0,
  4, 0, 0, 0, 0, 2, 0, 2, 8, 2, 0, 2, 0, 0, 6, 0,
  0, 4, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0,
  8, 0, 2, 0, 2, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 2, 4, 0, 0, 2,
  6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0,
  10, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 6, 2, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0,
  0, 4, 0, 2, 0, 0, 0, 0, 2, 0, 6, 0, 4, 0, 0, 0,
  10, 2, 0, 0, 2, 2, 0, 0, 2
]

def height100ThetaCoefficient (principal : Bool) (k : ℕ) : ℕ :=
  (if principal then principalCoefficients else otherCoefficients)[k]?.getD 0

private def multiplicity (principal : Bool) (k : ℕ) : ℕ :=
  ((characterThetaTermsUpTo (gaussThetaForm principal) 200).filter
    (fun xy ↦ (gaussThetaForm principal xy.1 xy.2).toNat = k)).card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem multiplicities_block (q : Fin 9) :
    ∀ principal : Bool, ∀ r : Fin 24,
      height100ThetaCoefficient principal (q.val * 24 + r.val) =
        multiplicity principal (q.val * 24 + r.val) := by
  fin_cases q <;> decide +kernel

private theorem multiplicities_checked (principal : Bool) (k : Fin 201) :
    height100ThetaCoefficient principal k = multiplicity principal k := by
  let q : Fin 9 := ⟨k.val / 24, by omega⟩
  let r : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩
  have h : q.val * 24 + r.val = k.val := by dsimp only [q, r]; omega
  simpa only [h] using multiplicities_block q principal r

theorem height100ThetaPolynomial_eq (principal : Bool) (q : ℂ) :
    (∑ xy ∈ characterThetaTermsUpTo (gaussThetaForm principal) 200,
      q ^ (gaussThetaForm principal xy.1 xy.2).toNat) =
      ∑ k ∈ range 201, (height100ThetaCoefficient principal k : ℂ) * q ^ k := by
  let Q := gaussThetaForm principal
  have hMap : ∀ xy ∈ characterThetaTermsUpTo Q 200, (Q xy.1 xy.2).toNat ∈ range 201 := by
    intro xy hxy
    rw [characterThetaTermsUpTo] at hxy
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hxy).2.2)
  rw [← sum_fiberwise_of_maps_to' hMap (fun k ↦ q ^ k)]
  apply sum_congr rfl
  intro k hk
  rw [sum_const, nsmul_eq_mul, multiplicities_checked principal ⟨k, mem_range.mp hk⟩]
  rfl

private theorem theta_moment_le (principal : Bool) :
    (∑ k ∈ range 201, (k : ℝ) * ‖(height100ThetaCoefficient principal k : ℂ)‖) ≤ 30000 := by
  simp only [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have h : (∑ k ∈ range 201, k * height100ThetaCoefficient principal k) ≤ 30000 := by
    cases principal <;> decide +kernel
  exact_mod_cast h

private def clippedHeat (q : ℤ) : ℤ := max 0 (min (height100ExpScale : ℤ) q)

private theorem clippedHeat_value (q : ℤ) :
    height100ExpValue (clippedHeat q) = max 0 (min 1 (height100ExpValue q)) := by
  have hScale : 0 < (height100ExpScale : ℝ) := by norm_num [height100ExpScale]
  have hInv : 0 ≤ (height100ExpScale : ℝ)⁻¹ := inv_nonneg.mpr hScale.le
  simp only [clippedHeat, height100ExpValue, Int.cast_max, Int.cast_min, Int.cast_zero,
    Int.cast_natCast, div_eq_mul_inv, max_mul_of_nonneg _ _ hInv,
    min_mul_of_nonneg _ _ hInv, zero_mul, mul_inv_cancel₀ hScale.ne']

private theorem clippedHeat_bounds {p : ℕ} (hp : p < 64) (i : Fin 96) :
    let r := height100ExpValue (clippedHeat (height100HeatNumerator p i))
    0 ≤ r ∧ r ≤ 1 ∧ |height100Heat p i - r| ≤ 3 / 10 ^ 84 := by
  rw [clippedHeat_value]
  let r := height100ExpValue (height100HeatNumerator p i)
  have h : |height100Heat p i - r| ≤ (3 / 10 ^ 84 : ℝ) := height100_heat_error hp i
  have hU := height100Heat_mem_unit p i
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _), abs_le.mpr ⟨?_, ?_⟩⟩
  · have hUpper : max 0 (min 1 r) ≤ height100Heat p i + 3 / 10 ^ 84 :=
      max_le (by linarith only [hU.1]) ((min_le_right _ _).trans (by linarith only [(abs_le.mp h).1]))
    linarith only [hUpper]
  · have hLower : height100Heat p i - 3 / 10 ^ 84 ≤ max 0 (min 1 r) :=
      (le_min (by linarith only [hU.2]) (by linarith only [(abs_le.mp h).2])).trans (le_max_right _ _)
    linarith only [hLower]

def height100ThetaOfHeat (principal : Bool) (q : ℤ) : ℤ :=
  intFixedPointHorner (fun k ↦ height100ThetaCoefficient principal k)
    (clippedHeat q) height100ExpScale 0 201

def height100ThetaNumerator (principal : Bool) (p : ℕ) (i : Fin 96) : ℤ :=
  height100ThetaOfHeat principal (height100HeatNumerator p i)

def height100Theta (principal : Bool) (p : ℕ) (i : Fin 96) : ℂ :=
  ∑ xy ∈ characterThetaTermsUpTo (gaussThetaForm principal) 200,
    (height100Heat p i : ℂ) ^ (gaussThetaForm principal xy.1 xy.2).toNat

theorem height100Theta_norm_le (principal : Bool) (p : ℕ) (i : Fin 96) :
    ‖height100Theta principal p i‖ ≤ 300 := by
  have hq : ‖(height100Heat p i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (height100Heat_mem_unit p i).1]
    exact (height100Heat_mem_unit p i).2
  have hSum : (∑ k ∈ range 201, height100ThetaCoefficient principal k) ≤ 300 := by
    cases principal <;> decide +kernel
  unfold height100Theta
  rw [height100ThetaPolynomial_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun k ↦ (height100ThetaCoefficient principal k : ℝ)) ?_).trans ?_)
  · intro k _
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hq)
  · exact_mod_cast hSum

theorem height100_theta_error (principal : Bool) {p : ℕ} (hp : p < 64) (i : Fin 96) :
    ‖height100Theta principal p i -
      (height100ExpValue (height100ThetaNumerator principal p i) : ℂ)‖ ≤ 1 / 10 ^ 79 := by
  let q : ℂ := (height100Heat p i : ℂ)
  let h := clippedHeat (height100HeatNumerator p i)
  let v : ℂ := gaussianScaled ⟨h, 0⟩ height100ExpScale
  obtain ⟨hv₀, hv₁, hvE⟩ := clippedHeat_bounds hp i
  have hq : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (height100Heat_mem_unit p i).1]
    exact (height100Heat_mem_unit p i).2
  have hv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [gaussianScaled_height100ExpValue, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv₀]
    exact hv₁
  have hE : ‖q - v‖ ≤ (3 / 10 ^ 84 : ℝ) := by
    dsimp only [q, v]
    rw [gaussianScaled_height100ExpValue, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hvE
  have hModel := (norm_polynomial_sub_le_on_unit_disk
    (fun k ↦ (height100ThetaCoefficient principal k : ℂ)) 201 hq hv).trans
      (mul_le_mul (theta_moment_le principal) hE (norm_nonneg _) (by norm_num))
  have hRound := norm_polynomial_sub_gaussianFixedPointHorner_le
    (fun k ↦ (height100ThetaCoefficient principal k : ℤ)) ⟨h, 0⟩
    (s := height100ExpScale) (by norm_num [height100ExpScale]) hv 0 201
  rw [gaussianFixedPointHorner_real_eq] at hRound
  have hPolynomial : ‖(∑ k ∈ range 201, (height100ThetaCoefficient principal k : ℂ) * v ^ k) -
      (height100ExpValue (height100ThetaNumerator principal p i) : ℂ)‖ ≤
      201 * (2 / (height100ExpScale : ℝ)) := by
    simpa only [zero_add, Int.cast_natCast, Nat.cast_ofNat, v, h, height100ThetaNumerator,
      height100ThetaOfHeat, gaussianScaled_height100ExpValue] using hRound
  unfold height100Theta
  rw [height100ThetaPolynomial_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ range 201,
    (height100ThetaCoefficient principal k : ℂ) * v ^ k) _).trans
    ((add_le_add hModel hPolynomial).trans (by norm_num [height100ExpScale]))

#print axioms height100ThetaPolynomial_eq
#print axioms height100Theta_norm_le
#print axioms height100_theta_error

end
end FieldTarget
