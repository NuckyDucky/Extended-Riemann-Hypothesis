import DedekindPositivePrimeArea
import DedekindFactorialRootCount
import DedekindIntegralGenerator
import DyadicCellArea

/-! Finite prime products for the all-field positive-area criterion. -/

namespace DyadicPrimeWindow

open Finset

noncomputable section

/-- The same positive-area allowance, stated using just the cell scores. -/
def CofinalPositiveCellArea (score : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    positiveAreaCellSum score (1 / 2) U ((1 + δ) * U) ≤ Real.exp (κ * U)

/-- Bounded cutoff cells have no effect on an arbitrarily late estimate. -/
theorem cofinalPositiveCellArea_congr {f g : ℕ → ℝ} {M : ℕ}
    (h : ∀ m ≥ M, f m = g m) :
    CofinalPositiveCellArea f ↔ CofinalPositiveCellArea g := by
  have transfer {c d : ℕ → ℝ} (hcd : ∀ m ≥ M, c m = d m)
      (hc : CofinalPositiveCellArea c) : CofinalPositiveCellArea d := by
    intro κ hκ hκ₁
    obtain ⟨δ, hδ, hW⟩ := hc κ hκ hκ₁
    refine ⟨δ, hδ, fun U₀ ↦ ?_⟩
    let L := Real.log ((M : ℝ) + 1)
    obtain ⟨U, hU₀, hU, hA⟩ := hW (max U₀ L)
    refine ⟨U, (le_max_left _ _).trans hU₀, hU, ?_⟩
    have hExp : (M : ℝ) + 1 ≤ Real.exp U :=
      (Real.log_le_iff_le_exp (by positivity)).mp ((le_max_right _ _).trans hU₀)
    have hFloor : M ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by linarith)
    have hEq : positiveAreaCellSum c (1 / 2) U ((1 + δ) * U) =
        positiveAreaCellSum d (1 / 2) U ((1 + δ) * U) := by
      unfold positiveAreaCellSum
      apply sum_congr rfl
      intro m hm
      rw [hcd m (hFloor.trans (mem_Ico.mp hm).1)]
    exact hEq ▸ hA
  exact ⟨transfer h, transfer (fun m hm ↦ (h m hm).symm)⟩

#print axioms cofinalPositiveCellArea_congr

end
end DyadicPrimeWindow

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField DyadicPrimeWindow Finset Polynomial
open scoped NumberField

noncomputable section

/-- Multiply the primes of a cutoff cell with supplied integer exponents. -/
def primeCellProduct (r : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ (cellIndices m).filter Nat.Prime, p ^ r p

/-- The logarithmic difference corresponding to the weights `1 - r p`. -/
def productCellScore (r : ℕ → ℕ) (m : ℕ) : ℝ :=
  Real.log (primeCellProduct (fun _ ↦ 1) m : ℝ) - Real.log (primeCellProduct r m : ℝ)

private theorem primeCellProduct_pos (r : ℕ → ℕ) (m : ℕ) : 0 < primeCellProduct r m := by
  exact prod_pos fun p hp ↦ pow_pos (mem_filter.mp hp).2.pos _

private theorem log_primeCellProduct (r : ℕ → ℕ) (m : ℕ) :
    Real.log (primeCellProduct r m : ℝ) =
      ∑ p ∈ (cellIndices m).filter Nat.Prime, (r p : ℝ) * Real.log p := by
  rw [primeCellProduct, Nat.cast_prod, Real.log_prod (fun p hp ↦
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero))]
  simp_rw [Nat.cast_pow, Real.log_pow]

theorem productCellScore_eq_sum (r : ℕ → ℕ) (m : ℕ) :
    productCellScore r m =
      ∑ p ∈ (cellIndices m).filter Nat.Prime, (1 - (r p : ℝ)) * Real.log p := by
  rw [productCellScore, log_primeCellProduct, log_primeCellProduct, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  push_cast
  ring

/-- The sign of the score is decided by two positive integers. -/
theorem productCellScore_pos_iff (r : ℕ → ℕ) (m : ℕ) :
    0 < productCellScore r m ↔ primeCellProduct r m < primeCellProduct (fun _ ↦ 1) m := by
  have hL : 0 < (primeCellProduct r m : ℝ) := by exact_mod_cast primeCellProduct_pos r m
  have hR : 0 < (primeCellProduct (fun _ ↦ 1) m : ℝ) := by
    exact_mod_cast primeCellProduct_pos (fun _ ↦ 1) m
  rw [productCellScore, sub_pos, Real.log_lt_log_iff hL hR]
  exact_mod_cast Iff.rfl

variable (K : Type*) [Field K] [NumberField K]

theorem dedekindPrimeCellSum_eq_productScore (m : ℕ) :
    (∑ p ∈ cellIndices m, dedekindPrimeScore K p) =
      productCellScore (fun p ↦ residueDegreeMass K p 1) m := by
  rw [productCellScore_eq_sum, sum_filter (s := cellIndices m) Nat.Prime]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, dedekindPrimeScore_prime K hp]
  · rw [ite_eq_right hp, dedekindPrimeScore_nonprime K hp]

theorem cofinalDedekindPositiveArea_iff_productCells :
    DedekindCofinalPositiveArea K ↔
      CofinalPositiveCellArea (fun m ↦ productCellScore (fun p ↦ residueDegreeMass K p 1) m) := by
  have hScore : (fun m ↦ ∑ p ∈ cellIndices m, dedekindPrimeScore K p) =
      (fun m ↦ productCellScore (fun p ↦ residueDegreeMass K p 1) m) :=
    funext (dedekindPrimeCellSum_eq_productScore K)
  have hArea {U δ : ℝ} (hU : 0 ≤ U) (hδ : 0 < δ) :=
    positiveAreaCellSum_eq_windowPositiveArea (dedekindPrimeScore K)
      (a := 1 / 2) (by norm_num) hU hδ.le
  simp only [hScore] at hArea
  constructor
  · intro h κ hκ hκ₁
    obtain ⟨δ, hδ, hW⟩ := h κ hκ hκ₁
    refine ⟨δ, hδ, fun U₀ ↦ ?_⟩
    obtain ⟨U, hU₀, hA⟩ := hW (max U₀ 0)
    have hU := (le_max_right _ _).trans hU₀
    exact ⟨U, (le_max_left _ _).trans hU₀, hU, (hArea hU hδ).trans_le hA⟩
  · intro h κ hκ hκ₁
    obtain ⟨δ, hδ, hW⟩ := h κ hκ hκ₁
    refine ⟨δ, hδ, fun U₀ ↦ ?_⟩
    obtain ⟨U, hU₀, hU, hA⟩ := hW U₀
    exact ⟨U, hU₀, (hArea hU hδ).symm.trans_le hA⟩

/-- A conductor exponent below half the integer cutoff puts every prime in
the cell inside the Kummer–Dedekind comparison. -/
theorem factorialProductCellScore_eq_of_large (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) :
    productCellScore (factorialGcdRootCount (minpoly ℤ θ) m) m =
      productCellScore (fun p ↦ residueDegreeMass K p 1) m := by
  rw [productCellScore_eq_sum, productCellScore_eq_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hInd, hPrime⟩ := mem_filter.mp hp
  obtain ⟨hUpper, hLower⟩ := mem_filter.mp hInd
  have hpLe : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hUpper)
  have hpGt : RingOfIntegers.exponent θ < p := by omega
  have hGood : ¬ p ∣ RingOfIntegers.exponent θ :=
    fun hd ↦ hpGt.not_ge (Nat.le_of_dvd hθ hd)
  rw [← residueDegreeMass_one_eq_factorialGcdRootCount K θ hPrime hGood hpLe]

/-- The factorial product formulation has the same cofinal quantifiers as
the original prime-ideal integral. -/
theorem cofinalDedekindPositiveArea_iff_factorialCells (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) :
    DedekindCofinalPositiveArea K ↔
      CofinalPositiveCellArea (fun m ↦ productCellScore (factorialGcdRootCount (minpoly ℤ θ) m) m) :=
  (cofinalDedekindPositiveArea_iff_productCells K).trans
    (cofinalPositiveCellArea_congr (fun _ hm ↦ factorialProductCellScore_eq_of_large K θ hθ hm)).symm

/-- Every number field has a monic integer polynomial whose finite cell
sums give the same cofinal area criterion. -/
theorem exists_factorialCellCriterion :
    ∃ f : ℤ[X], f.Monic ∧
      (DedekindCofinalPositiveArea K ↔
        CofinalPositiveCellArea (fun m ↦ productCellScore (factorialGcdRootCount f m) m)) := by
  obtain ⟨θ, hθ⟩ := exists_integral_element_exponent_pos K
  exact ⟨minpoly ℤ θ, minpoly.monic θ.isIntegral, cofinalDedekindPositiveArea_iff_factorialCells K θ hθ⟩

theorem dedekindZetaRH_of_factorialCellArea (θ : 𝓞 K)
    (hθ : 0 < RingOfIntegers.exponent θ) (hRH : RiemannHypothesis)
    (hArea : CofinalPositiveCellArea
      (fun m ↦ productCellScore (factorialGcdRootCount (minpoly ℤ θ) m) m)) :
    DedekindZetaRH K :=
  dedekindZetaRH_of_cofinal_positive_area K hRH
    ((cofinalDedekindPositiveArea_iff_factorialCells K θ hθ).mpr hArea)

#print axioms productCellScore_pos_iff
#print axioms dedekindPrimeCellSum_eq_productScore
#print axioms cofinalDedekindPositiveArea_iff_productCells
#print axioms factorialProductCellScore_eq_of_large
#print axioms cofinalDedekindPositiveArea_iff_factorialCells
#print axioms exists_factorialCellCriterion
#print axioms dedekindZetaRH_of_factorialCellArea

end
end FieldTarget
