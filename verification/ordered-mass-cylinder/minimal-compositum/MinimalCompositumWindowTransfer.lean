import MinimalCompositumExponentBound
import MinimalCompositumPrimeEvents

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical
open private cell_sum from MinimalCompositumPrimeEvents
open private pos_score from MinimalCompositumClosedWindows

noncomputable section

/-- Log-weighted split prefix with the same unramified primes on both sides of the tower. -/
def goodSplitTheta (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), if relativeGoodPrime CommutatorField Upper p ∧
    rationalPrimeSplitsCompletely F p then Real.log p else 0

/-- The exact signed balance through the integer cutoff, before taking its dyadic difference. -/
def signedPrimePrefix (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), relativeGoodPrimeScore CommutatorField Upper p

theorem signedPrimePrefix_eq_splitTheta (n : ℕ) :
    signedPrimePrefix n = 8 * goodSplitTheta CommutatorField n - 24 * goodSplitTheta Upper n := by
  have hB : Module.finrank ℚ CommutatorField = 8 := commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  unfold signedPrimePrefix goodSplitTheta
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hg : relativeGoodPrime CommutatorField Upper p
  · rw [relativeGoodPrimeScore, ite_eq_left hg, relativeDedekindPrimeScore_of_splitTower
      CommutatorField Upper hg.1 hg.2.1 hg.2.2, hB, upper_finrank]
    by_cases hb : rationalPrimeSplitsCompletely CommutatorField p
    · by_cases hl : rationalPrimeSplitsCompletely Upper p
      · simp [hg,hb,hl]
        ring
      · simp [hg,hb,hl]
    · have hl : ¬ rationalPrimeSplitsCompletely Upper p := fun h ↦ hb
        (rationalPrimeSplitsCompletely_of_tower CommutatorField Upper hg.1 hg.2.1 hg.2.2 h)
      simp [hg,hb,hl]
  · simp [relativeGoodPrimeScore,hg]

theorem historicalCellScore_eq_signedPrimePrefix_sub {m : ℕ} (hm : 46 ≤ m) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      signedPrimePrefix m - signedPrimePrefix (m/2) :=
  (relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 hm).trans (cell_sum _ m)

/-- One sharp signed prefix estimate controls every dyadic window from an explicit cutoff. -/
theorem cofinalExponent_le_of_signedPrimePrefix {σ C : ℝ} {M : ℕ}
    (hs : 1/2 < σ) (hs' : σ < 3/2) (hC : 0 ≤ C)
    (h : ∀ n ≥ M, |signedPrimePrefix n| ≤ C * Real.exp (σ * Real.log (n:ℝ))) :
    cofinalPrimeAreaExponent ≤ σ-1/2 := by
  apply cofinalExponent_le_of_ratio_growth (C := C/4) (M := max 46 (2*M))
    (by linarith) (by linarith) (by positivity)
  intro m hm
  have h46 : 46 ≤ m := (le_max_left _ _).trans hm
  have h2M : 2*M ≤ m := (le_max_right _ _).trans hm
  have hh : M ≤ m/2 := by omega
  have hmono : Real.exp (σ * Real.log (m/2:ℕ)) ≤ Real.exp (σ * Real.log (m:ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < m/2)) (Nat.cast_le.mpr (by omega))
  have hdiff := (abs_sub _ _).trans (add_le_add (h m (by omega))
    ((h (m/2) hh).trans (mul_le_mul_of_nonneg_left hmono hC)))
  have hscore := pos_score m
  rw [historicalCellScore_eq_signedPrimePrefix_sub h46] at hscore
  have hpos : max (signedPrimePrefix m - signedPrimePrefix (m/2)) 0 ≤
      |signedPrimePrefix m - signedPrimePrefix (m/2)| :=
    max_le (le_abs_self _) (abs_nonneg _)
  rw [show (1/2:ℝ)+(σ-1/2) = σ by ring]
  linarith only [hscore, hpos, hdiff]

/-- Sharp Chebotarev theta errors for each completely split class. Each ε has its own
constant and first cutoff. Both fields use the same normalization and the same cutoff. -/
def HasSplitThetaEstimate (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C ≥ 0, ∃ M : ℕ, ∀ n ≥ M,
    |goodSplitTheta CommutatorField n - (n:ℝ)/8| ≤ C * Real.exp ((β+ε)*Real.log n) ∧
    |goodSplitTheta Upper n - (n:ℝ)/24| ≤ C * Real.exp ((β+ε)*Real.log n)

/-- The density main terms cancel. The area exponent loses precisely the square-root
normalization when the two sharp Chebotarev estimates are supplied. -/
theorem cofinalExponent_le_of_splitTheta {β : ℝ} (hb : 1/2 ≤ β) (hb' : β < 1)
    (h : HasSplitThetaEstimate β) : cofinalPrimeAreaExponent ≤ β-1/2 := by
  by_contra! hbad
  let e := min ((cofinalPrimeAreaExponent-(β-1/2))/2) ((1-β)/2)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have hsmall : e ≤ (cofinalPrimeAreaExponent-(β-1/2))/2 := min_le_left _ _
  have htop : e ≤ (1-β)/2 := min_le_right _ _
  obtain ⟨C,hC,M,H⟩ := h e he
  have bound := cofinalExponent_le_of_signedPrimePrefix (σ := β+e) (C := 32*C) (M := M)
    (by linarith) (by linarith) (by positivity) (fun n hn ↦ by
      obtain ⟨h1,h2⟩ := H n hn
      rw [signedPrimePrefix_eq_splitTheta]
      have eq : 8 * goodSplitTheta CommutatorField n - 24 * goodSplitTheta Upper n =
          8 * (goodSplitTheta CommutatorField n - (n:ℝ)/8) -
            24 * (goodSplitTheta Upper n - (n:ℝ)/24) := by ring
      rw [eq]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 24)]
      linarith only [h1,h2])
  linarith

theorem cofinalExponent_le_three_eighths_of_splitTheta
    (h : HasSplitThetaEstimate (7/8)) : cofinalPrimeAreaExponent ≤ 3/8 := by
  have bound := cofinalExponent_le_of_splitTheta (β := 7/8) (by norm_num) (by norm_num) h
  linarith

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.signedPrimePrefix_eq_splitTheta
#print axioms FieldTarget.MinimalCompositum.historicalCellScore_eq_signedPrimePrefix_sub
#print axioms FieldTarget.MinimalCompositum.cofinalExponent_le_of_signedPrimePrefix
#print axioms FieldTarget.MinimalCompositum.cofinalExponent_le_of_splitTheta
#print axioms FieldTarget.MinimalCompositum.cofinalExponent_le_three_eighths_of_splitTheta
