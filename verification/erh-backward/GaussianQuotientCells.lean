import GaussianFactorialCells
import DedekindFactorialLatticeIndex

/-! Step 3: transport the original polynomial quotient cardinality to the
certified factorial centered cell. Preserve the integral-generator and
squarefree-cutoff hypotheses. The lower cardinality estimate is an explicit
arithmetic obligation; the old RH-dependent receiver is not used. -/
namespace FieldTarget
open Finset NumberField Polynomial DyadicPrimeWindow ERH.ExternalResearch
open scoped Classical NumberField BigOperators
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem backward_historical_quotient_cell (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) =
        ((m-m/2:ℕ):ℝ) - Real.log (factorialCellIndex (minpoly ℤ θ) m : ℝ) := by
  rw [factorialCellIndex_eq_primeCellProduct (minpoly.monic θ.isIntegral) hm4]
  exact backward_historical_factorial_cell K θ hθ hm

theorem backward_exists_quotient_cell_representation :
    ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧
      ∀ m : ℕ, max 4 (2 * RingOfIntegers.exponent θ) ≤ m →
        signedPrefix (allFieldGaussianCoeff K) m -
          signedPrefix (allFieldGaussianCoeff K) (m/2) =
          ((m-m/2:ℕ):ℝ) - Real.log (factorialCellIndex (minpoly ℤ θ) m : ℝ) := by
  obtain ⟨θ,hθ⟩ := exists_integral_element_exponent_pos K
  exact ⟨θ,hθ,fun _ hm => backward_historical_quotient_cell K θ hθ
    ((le_max_right _ _).trans hm) ((le_max_left _ _).trans hm)⟩

theorem backward_quotient_index_positive {f : ℤ[X]} (hf : f.Monic)
    {m : ℕ} (hm : 4 ≤ m) : 0 < factorialCellIndex f m := by
  rw [factorialCellIndex_eq_primeCellProduct hf hm, primeCellProduct]
  exact Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _

theorem backward_quotient_log_lower_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m) (E : ℝ) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) ≤ E ↔
    ((m-m/2:ℕ):ℝ) - E ≤ Real.log (factorialCellIndex (minpoly ℤ θ) m : ℝ) := by
  rw [backward_historical_quotient_cell K θ hθ hm hm4]
  constructor <;> intro h <;> linarith

/-- A positive divisor of the actual quotient index can supply a lower
bound. This does not assume the existence of a large divisor. -/
theorem backward_cell_upper_of_index_divisor (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m d : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (hd : 0 < d) (hdiv : d ∣ factorialCellIndex (minpoly ℤ θ) m)
    (E : ℝ) (hlog : ((m-m/2:ℕ):ℝ) - E ≤ Real.log (d:ℝ)) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) ≤ E := by
  have hpos := backward_quotient_index_positive (minpoly.monic θ.isIntegral) hm4
  have hle : (d:ℝ) ≤ (factorialCellIndex (minpoly ℤ θ) m:ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hdiv
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact (backward_quotient_log_lower_iff K θ hθ hm hm4 E).mpr
    (hlog.trans (Real.log_le_log hd' hle))

/-- Keep the exact factorial cell at every early index where the
squarefree quotient comparison is not applicable. -/
def historicalQuotientCenteredCell (θ : 𝓞 K) (m : ℕ) : ℝ :=
  if max 4 (2 * RingOfIntegers.exponent θ) ≤ m then
    ((m-m/2:ℕ):ℝ) - Real.log (factorialCellIndex (minpoly ℤ θ) m : ℝ)
  else historicalFactorialCenteredCell K θ m

theorem historicalQuotientCenteredCell_eq (θ : 𝓞 K)
    (_hθ : 0 < RingOfIntegers.exponent θ) (m : ℕ) :
    historicalQuotientCenteredCell K θ m = historicalFactorialCenteredCell K θ m := by
  by_cases hm : max 4 (2 * RingOfIntegers.exponent θ) ≤ m
  · rw [historicalQuotientCenteredCell, ite_eq_left hm, historicalFactorialCenteredCell,
      ite_eq_left ((le_max_right _ _).trans hm),
      factorialCellIndex_eq_primeCellProduct (minpoly.monic θ.isIntegral)
        ((le_max_left _ _).trans hm)]
  · rw [historicalQuotientCenteredCell, ite_eq_right hm]

def HistoricalQuotientCellPowerUpper (θ : 𝓞 K) : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C≥(0:ℝ), ∀ m : ℕ,
    historicalQuotientCenteredCell K θ m ≤ C*(m:ℝ)^(1/2+ε)

theorem historicalQuotientCellPowerUpper_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) :
    HistoricalQuotientCellPowerUpper K θ ↔ HistoricalFactorialCellPowerUpper K θ := by
  unfold HistoricalQuotientCellPowerUpper HistoricalFactorialCellPowerUpper
  simp_rw [historicalQuotientCenteredCell_eq K θ hθ]

theorem allFieldGaussian_area_of_quotient_cell_power (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ)
    (h : HistoricalQuotientCellPowerUpper K θ) :
    AllFieldGaussianAreaBudget K :=
  allFieldGaussian_area_of_factorial_cell_power K θ hθ
    ((historicalQuotientCellPowerUpper_iff K θ hθ).mp h)

def HistoricalQuotientCellEnvelopeWindowBudget (θ : 𝓞 K) : Prop :=
  ∀ κ : ℝ, 0<κ → κ<1/2 → ∃ δ>0, ∀ U₀ : ℝ, ∃ U≥U₀,
    ∃ (N : ℕ) (A : ℕ → ℝ), 0≤A 0 ∧
      (∀ n : ℕ, 0<n → n≤N →
        historicalQuotientCenteredCell K θ n ≤ A n-A (n/2)) ∧
      windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U ≤
        Real.exp (κ*U)

theorem historicalQuotientCellEnvelopeWindowBudget_iff (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) :
    HistoricalQuotientCellEnvelopeWindowBudget K θ ↔ HistoricalFactorialCellEnvelopeWindowBudget K θ := by
  unfold HistoricalQuotientCellEnvelopeWindowBudget HistoricalFactorialCellEnvelopeWindowBudget
  simp_rw [historicalQuotientCenteredCell_eq K θ hθ]

theorem allFieldGaussian_area_of_quotient_cell_windows (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ)
    (h : HistoricalQuotientCellEnvelopeWindowBudget K θ) :
    AllFieldGaussianAreaBudget K :=
  allFieldGaussian_area_of_factorial_cell_windows K θ hθ
    ((historicalQuotientCellEnvelopeWindowBudget_iff K θ hθ).mp h)

end

theorem supplied_erh_of_all_field_quotient_cell_power
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧ HistoricalQuotientCellPowerUpper K θ) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_all_field_gaussian_areas
  intro K _ _
  obtain ⟨θ,hθ,hP⟩ := h K
  exact allFieldGaussian_area_of_quotient_cell_power K θ hθ hP

theorem supplied_erh_of_all_field_quotient_cell_windows
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ ∧ HistoricalQuotientCellEnvelopeWindowBudget K θ) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_all_field_gaussian_areas
  intro K _ _
  obtain ⟨θ,hθ,hP⟩ := h K
  exact allFieldGaussian_area_of_quotient_cell_windows K θ hθ hP

end FieldTarget

#print axioms FieldTarget.factorialCellIndex_eq_primeCellProduct
#print axioms FieldTarget.backward_historical_quotient_cell
#print axioms FieldTarget.backward_exists_quotient_cell_representation
#print axioms FieldTarget.backward_quotient_index_positive
#print axioms FieldTarget.backward_quotient_log_lower_iff
#print axioms FieldTarget.backward_cell_upper_of_index_divisor
#print axioms FieldTarget.historicalQuotientCenteredCell_eq
#print axioms FieldTarget.historicalQuotientCellPowerUpper_iff
#print axioms FieldTarget.allFieldGaussian_area_of_quotient_cell_power
#print axioms FieldTarget.historicalQuotientCellEnvelopeWindowBudget_iff
#print axioms FieldTarget.allFieldGaussian_area_of_quotient_cell_windows
#print axioms FieldTarget.supplied_erh_of_all_field_quotient_cell_power
#print axioms FieldTarget.supplied_erh_of_all_field_quotient_cell_windows
