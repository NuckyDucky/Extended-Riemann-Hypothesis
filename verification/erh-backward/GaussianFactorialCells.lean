import GaussianHistoricalCells

/-! Step 2: compose the accepted centered-cell identity with the original
factorial/GCD product theorem. Keep all exceptional cells exact. Neither
receiver assumes that the arithmetic bound has already been established. -/

namespace FieldTarget
open Finset NumberField Polynomial DyadicPrimeWindow ERH.ExternalResearch
open scoped Classical NumberField BigOperators
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- Recover the integer-count baseline from the historical log-product
score without changing the definition of that score. -/
theorem backward_primeCellProduct_one_log (m : ℕ) :
    Real.log (primeCellProduct (fun _ => 1) m : ℝ) =
      ∑ p ∈ (cellIndices m).filter Nat.Prime, Real.log p := by
  have h := productCellScore_eq_sum (fun _ => 0) m
  simpa [productCellScore, primeCellProduct] using h

/-- This is exactly the historical factorial/GCD product, not a new
prime-weight convention. -/
theorem backward_historical_factorial_cell (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) =
      ((m-m/2:ℕ):ℝ) -
        Real.log (primeCellProduct (factorialGcdRootCount (minpoly ℤ θ) m) m : ℝ) := by
  rw [backward_historical_product_cell K m,
    ← factorialProductCellScore_eq_of_large K θ hθ hm,
    productCellScore, backward_primeCellProduct_one_log]
  ring

/-- Every field has an integral generator admitting this exact late-cell
product representation. -/
theorem backward_exists_factorial_cell_representation :
    ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧
      ∀ m : ℕ, 2 * RingOfIntegers.exponent θ ≤ m →
        signedPrefix (allFieldGaussianCoeff K) m -
          signedPrefix (allFieldGaussianCoeff K) (m/2) =
          ((m-m/2:ℕ):ℝ) -
            Real.log (primeCellProduct (factorialGcdRootCount (minpoly ℤ θ) m) m : ℝ) := by
  obtain ⟨θ,hθ⟩ := exists_integral_element_exponent_pos K
  exact ⟨θ,hθ,fun _ hm => backward_historical_factorial_cell K θ hθ hm⟩

/-- Record the direction of the arithmetic inequality: a lower bound for
the factorial log product gives an upper bound for the signed cell. -/
theorem backward_factorial_log_lower_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (E : ℝ) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) ≤ E ↔
      ((m-m/2:ℕ):ℝ) - E ≤
        Real.log (primeCellProduct (factorialGcdRootCount (minpoly ℤ θ) m) m : ℝ) := by
  rw [backward_historical_factorial_cell K θ hθ hm]
  constructor <;> intro hh <;> linarith

/-- The cutoff exceptions are handled with the original exact cell
arithmetic; no early cell is silently omitted from a prefix envelope. -/
def historicalFactorialCenteredCell (θ : 𝓞 K) (m : ℕ) : ℝ :=
  if 2 * RingOfIntegers.exponent θ ≤ m then
    ((m-m/2:ℕ):ℝ) -
      Real.log (primeCellProduct (factorialGcdRootCount (minpoly ℤ θ) m) m : ℝ)
  else ∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n

theorem historicalFactorialCenteredCell_eq (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) (m : ℕ) :
    historicalFactorialCenteredCell K θ m =
      ∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n := by
  by_cases hm : 2 * RingOfIntegers.exponent θ ≤ m
  · rw [historicalFactorialCenteredCell, ite_eq_left hm]
    exact (backward_historical_factorial_cell K θ hθ hm).symm.trans
      (backward_historical_cell_eq K m)
  · rw [historicalFactorialCenteredCell, ite_eq_right hm]

def HistoricalFactorialCellPowerUpper (θ : 𝓞 K) : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C≥(0:ℝ), ∀ m : ℕ,
    historicalFactorialCenteredCell K θ m ≤ C*(m:ℝ)^(1/2+ε)

theorem historicalFactorialCellPowerUpper_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) :
    HistoricalFactorialCellPowerUpper K θ ↔ HistoricalCenteredCellPowerUpper K := by
  unfold HistoricalFactorialCellPowerUpper HistoricalCenteredCellPowerUpper
  simp_rw [historicalFactorialCenteredCell_eq K θ hθ]

theorem allFieldGaussian_area_of_factorial_cell_power (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ)
    (h : HistoricalFactorialCellPowerUpper K θ) :
    AllFieldGaussianAreaBudget K :=
  allFieldGaussian_area_of_historical_cell_power K
    ((historicalFactorialCellPowerUpper_iff K θ hθ).mp h)

def HistoricalFactorialCellEnvelopeWindowBudget (θ : 𝓞 K) : Prop :=
  ∀ κ : ℝ, 0<κ → κ<1/2 → ∃ δ>0, ∀ U₀ : ℝ, ∃ U≥U₀,
    ∃ (N : ℕ) (A : ℕ → ℝ), 0≤A 0 ∧
      (∀ n : ℕ, 0<n → n≤N →
        historicalFactorialCenteredCell K θ n ≤ A n-A (n/2)) ∧
      windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U ≤
        Real.exp (κ*U)

theorem historicalFactorialCellEnvelopeWindowBudget_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) :
    HistoricalFactorialCellEnvelopeWindowBudget K θ ↔ HistoricalCellEnvelopeWindowBudget K := by
  unfold HistoricalFactorialCellEnvelopeWindowBudget HistoricalCellEnvelopeWindowBudget
  simp_rw [historicalFactorialCenteredCell_eq K θ hθ]

theorem allFieldGaussian_area_of_factorial_cell_windows (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ)
    (h : HistoricalFactorialCellEnvelopeWindowBudget K θ) :
    AllFieldGaussianAreaBudget K :=
  allFieldGaussian_area_of_historical_cells K
    ((historicalFactorialCellEnvelopeWindowBudget_iff K θ hθ).mp h)

end

theorem supplied_erh_of_all_field_factorial_cell_power
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧ HistoricalFactorialCellPowerUpper K θ) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_all_field_gaussian_areas
  intro K _ _
  obtain ⟨θ,hθ,hP⟩ := h K
  exact allFieldGaussian_area_of_factorial_cell_power K θ hθ hP

theorem supplied_erh_of_all_field_factorial_cell_windows
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧ HistoricalFactorialCellEnvelopeWindowBudget K θ) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_all_field_gaussian_areas
  intro K _ _
  obtain ⟨θ,hθ,hP⟩ := h K
  exact allFieldGaussian_area_of_factorial_cell_windows K θ hθ hP

end FieldTarget

#print axioms FieldTarget.backward_primeCellProduct_one_log
#print axioms FieldTarget.backward_historical_factorial_cell
#print axioms FieldTarget.backward_exists_factorial_cell_representation
#print axioms FieldTarget.backward_factorial_log_lower_iff
#print axioms FieldTarget.historicalFactorialCenteredCell_eq
#print axioms FieldTarget.historicalFactorialCellPowerUpper_iff
#print axioms FieldTarget.allFieldGaussian_area_of_factorial_cell_power
#print axioms FieldTarget.historicalFactorialCellEnvelopeWindowBudget_iff
#print axioms FieldTarget.allFieldGaussian_area_of_factorial_cell_windows
#print axioms FieldTarget.supplied_erh_of_all_field_factorial_cell_power
#print axioms FieldTarget.supplied_erh_of_all_field_factorial_cell_windows
