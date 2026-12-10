import GaussianBackwardWindows
import GaussianAllFieldGrowth
import DedekindCenteredPrimeArea

/-! Direct transport from the original centered cell and residue-product
constructions to the exact Gaussian receiver. No RH or ERH assumptions.
Historical cofinal cell area is kept separate from the sufficient finite
envelope and global dyadic growth inputs. -/
namespace FieldTarget
open Finset NumberField DyadicPrimeWindow ERH.ExternalResearch
open scoped BigOperators Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The actual historical cell is exactly the difference of the two
prefixes in SquareRootDyadicUpper, including the zero-index convention. -/
theorem backward_historical_cell_eq (m : ℕ) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) =
    ∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n := by
  classical
  have hset : cellIndices m = range (m+1) \ range (m/2+1) := by
    ext n
    simp only [cellIndices, mem_filter, mem_range, mem_sdiff]
    omega
  have hs : range (m/2+1) ⊆ range (m+1) := range_mono (by omega)
  have hsum :
      (∑ n ∈ range (m+1) \ range (m/2+1), allFieldGaussianCoeff K n) +
        (∑ n ∈ range (m/2+1), allFieldGaussianCoeff K n) =
      ∑ n ∈ range (m+1), allFieldGaussianCoeff K n :=
    Finset.sum_sdiff hs
  calc
    _ = ∑ n ∈ range (m+1) \ range (m/2+1), allFieldGaussianCoeff K n := by
      unfold signedPrefix
      linarith only [hsum]
    _ = ∑ n ∈ cellIndices m, allFieldGaussianCoeff K n := by rw [hset]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      have h := (mem_filter.mp hn).2
      have hn0 : n ≠ 0 := by omega
      simp [allFieldGaussianCoeff, hn0, GaussianCenteredHistoric.centeredDedekindPrimeScore,
        centeredDedekindPrimeScore]

/-- Reuse the historical exact residue-degree prime product, with its original
prime-log baseline explicitly replaced by the centered integer count. -/
theorem backward_historical_product_cell (m : ℕ) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) =
    ((m-m/2:ℕ):ℝ) + productCellScore (fun p => residueDegreeMass K p 1) m -
      ∑ p ∈ (cellIndices m).filter Nat.Prime, Real.log p := by
  classical
  have hcell : cellIndices m = Finset.Ioc (m/2) m := by
    ext n
    simp only [cellIndices, mem_filter, mem_range, mem_Ioc]
    omega
  have hcard : (cellIndices m).card = m-m/2 := by rw [hcell, Nat.card_Ioc]
  have hPoint (n : ℕ) : centeredDedekindPrimeScore K n =
      1 + dedekindPrimeScore K n - if n.Prime then Real.log n else 0 := by
    by_cases hp : n.Prime
    · simp only [centeredDedekindPrimeScore, hp, ↓reduceIte, dedekindPrimeScore_prime K hp]
      have hMass := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
      rw [pow_one] at hMass
      rw [hMass]
      ring
    · simp [centeredDedekindPrimeScore, hp, dedekindPrimeScore_nonprime K hp]
  rw [backward_historical_cell_eq K m]
  simp_rw [hPoint]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← sum_filter, dedekindPrimeCellSum_eq_productScore K m, hcard]

/-- The original completely split score is exactly the modern dyadic
prefix difference after the historical discriminant cutoff. -/
theorem backward_historical_split_cell [IsGalois ℚ K] {m : ℕ}
    (hm : 2*(NumberField.discr K).natAbs ≤ m) :
    signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2) =
      centeredSplitPrimeCellScore K m :=
  (backward_historical_cell_eq K m).trans
    (centeredDedekindPrimeCellSum_eq_splitPrimeCellScore K hm)

/-- Preserve the archived cofinal cell budget with its exact quantifiers.
This theorem does not identify the cell-area and Gaussian-area budgets. -/
theorem backward_historical_split_area_iff [IsGalois ℚ K] :
    CofinalPositiveCellArea (fun m => signedPrefix (allFieldGaussianCoeff K) m -
      signedPrefix (allFieldGaussianCoeff K) (m/2)) ↔
    CofinalPositiveCellArea (centeredSplitPrimeCellScore K) :=
  cofinalPositiveCellArea_congr (M := 2*(NumberField.discr K).natAbs)
    (fun _ hm => backward_historical_split_cell K hm)

/-- The historical cell-power obligation is a reformulation of the
already certified sufficient dyadic bound, not of mere cofinal cell area. -/
def HistoricalCenteredCellPowerUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C≥(0:ℝ), ∀ m : ℕ,
    (∑ n ∈ cellIndices m, centeredDedekindPrimeScore K n) ≤
      C*(m:ℝ)^(1/2+ε)

theorem backward_historical_cell_power_iff :
    HistoricalCenteredCellPowerUpper K ↔ SquareRootDyadicUpper (allFieldGaussianCoeff K) := by
  unfold HistoricalCenteredCellPowerUpper SquareRootDyadicUpper
  simp_rw [backward_historical_cell_eq K]

theorem allFieldGaussian_area_of_historical_cell_power
    (h : HistoricalCenteredCellPowerUpper K) : AllFieldGaussianAreaBudget K := by
  have hb (n : ℕ) :
      |allFieldGaussianCoeff K n| ≤ ((Module.finrank ℚ K : ℝ)+1)*(n:ℝ) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using allFieldGaussianCoeff_bound K n
  exact gaussian_area_of_dyadic_upper (allFieldGaussianCoeff_zero K) hb
    (backward_window_summable K) ((backward_historical_cell_power_iff K).mp h)

/-- Finite, non-global route: a recursively compatible historical cell
envelope supplies the signed prefix envelope on precisely the same cutoff. -/
theorem backward_prefix_of_historical_cell_envelope (N : ℕ) (A : ℕ → ℝ)
    (h0 : 0 ≤ A 0)
    (hA : ∀ n : ℕ, 0<n → n≤N →
      (∑ p ∈ cellIndices n, centeredDedekindPrimeScore K p) ≤ A n-A (n/2)) :
    ∀ n≤N, signedPrefix (allFieldGaussianCoeff K) n ≤ A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n=0
    · subst n
      simpa [signedPrefix, allFieldGaussianCoeff_zero] using h0
    · have hp : 0<n := Nat.pos_of_ne_zero hz
      have hlt : n/2<n := Nat.div_lt_self hp (by decide)
      have hi := ih (n/2) hlt (hlt.le.trans hn)
      have hc := hA n hp hn
      rw [← backward_historical_cell_eq K n] at hc
      linarith only [hi,hc]

def HistoricalCellEnvelopeWindowBudget : Prop :=
  ∀ κ : ℝ, 0<κ → κ<1/2 → ∃ δ>0, ∀ U₀ : ℝ, ∃ U≥U₀,
    ∃ (N : ℕ) (A : ℕ → ℝ), 0≤A 0 ∧
      (∀ n : ℕ, 0<n → n≤N →
        (∑ p ∈ cellIndices n, centeredDedekindPrimeScore K p) ≤ A n-A (n/2)) ∧
      windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U ≤
        Real.exp (κ*U)

theorem backward_prefix_budget_of_historical_cells
    (h : HistoricalCellEnvelopeWindowBudget K) : BackwardPrefixWindowBudget K := by
  intro κ hκ hκ'
  obtain ⟨δ,hδ,hW⟩ := h κ hκ hκ'
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  obtain ⟨U,hU,N,A,h0,hA,hBudget⟩ := hW U₀
  exact ⟨U,hU,N,A,backward_prefix_of_historical_cell_envelope K N A h0 hA,hBudget⟩

theorem allFieldGaussian_area_of_historical_cells
    (h : HistoricalCellEnvelopeWindowBudget K) : AllFieldGaussianAreaBudget K :=
  allFieldGaussian_area_of_backward_prefix K (backward_prefix_budget_of_historical_cells K h)

end

theorem supplied_erh_of_historical_cell_power
    (h : ∀ (K : Type) [Field K] [NumberField K], HistoricalCenteredCellPowerUpper K) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas
    (fun K _ _ => allFieldGaussian_area_of_historical_cell_power K (h K))

theorem supplied_erh_of_historical_cell_windows
    (h : ∀ (K : Type) [Field K] [NumberField K], HistoricalCellEnvelopeWindowBudget K) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas
    (fun K _ _ => allFieldGaussian_area_of_historical_cells K (h K))

end FieldTarget

#print axioms FieldTarget.backward_historical_cell_eq
#print axioms FieldTarget.backward_historical_product_cell
#print axioms FieldTarget.backward_historical_split_cell
#print axioms FieldTarget.backward_historical_split_area_iff
#print axioms FieldTarget.backward_historical_cell_power_iff
#print axioms FieldTarget.allFieldGaussian_area_of_historical_cell_power
#print axioms FieldTarget.backward_prefix_of_historical_cell_envelope
#print axioms FieldTarget.backward_prefix_budget_of_historical_cells
#print axioms FieldTarget.allFieldGaussian_area_of_historical_cells
#print axioms FieldTarget.supplied_erh_of_historical_cell_power
#print axioms FieldTarget.supplied_erh_of_historical_cell_windows
