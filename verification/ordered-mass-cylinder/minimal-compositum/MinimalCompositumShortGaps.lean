import MinimalCompositumPrimeEvents

/-! The two rectified areas on a short integer block are controlled by the local prime events. -/

namespace FieldTarget.MinimalCompositum

open DyadicPrimeWindow Finset
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

local notation "S" => relativeNonsplitPrimeCellScore CommutatorField Upper
local notation "W" => relativeGoodPrimeScore CommutatorField Upper

/-- The three possible signed coefficients are zero, eight, and minus sixteen. -/
theorem abs_good_prime_score_le (p : ℕ) : |W p| ≤ 16 * Real.log p := by
  have hlog := Real.log_natCast_nonneg p
  by_cases hg : relativeGoodPrime CommutatorField Upper p
  · have hdegree : Module.finrank ℚ CommutatorField = 8 :=
      commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
    rw [relativeGoodPrimeScore, ite_eq_left hg,
      relativeDedekindPrimeScore_of_splitTower CommutatorField Upper hg.1 hg.2.1 hg.2.2,
      hdegree, upper_finrank]
    by_cases hB : rationalPrimeSplitsCompletely CommutatorField p
    · rw [ite_eq_left hB]
      split_ifs <;> rw [abs_mul, abs_of_nonneg hlog]
      · norm_num
      · norm_num
        linarith only [hlog]
    · rw [ite_eq_right hB, abs_zero]
      exact mul_nonneg (by norm_num) hlog
  · rw [relativeGoodPrimeScore, ite_eq_right hg, abs_zero]
    exact mul_nonneg (by norm_num) hlog

/-- An even address can lose a prime and an odd address can gain one. From cell
46 onward each change is bounded by a single prime score. -/
theorem abs_historical_cell_step_le {m : ℕ} (hm : 46 ≤ m) :
    |S (m + 1) - S m| ≤ 16 * Real.log (m + 1 : ℕ) := by
  rw [historicalCellScore_change hm]
  by_cases he : 2 ∣ m + 1
  · have hn : ¬ (m + 1).Prime := by
      intro hp
      have htwo := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp he
      omega
    have hz : W (m + 1) = 0 := by simp [relativeGoodPrimeScore, relativeGoodPrime, hn]
    rw [ite_eq_left he, hz, zero_sub, abs_neg]
    refine (abs_good_prime_score_le ((m + 1) / 2)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
  · rw [ite_eq_right he, sub_zero]
    exact abs_good_prime_score_le (m + 1)

private theorem historical_cell_oscillation_le {p q : ℕ} (hp : 46 ≤ p) (hpq : p ≤ q) :
    |S q - S p| ≤ 16 * ((q - p : ℕ) : ℝ) * Real.log q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have hq : 0 < q := by omega
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr (Nat.le_succ q))
    have hstep := abs_historical_cell_step_le (hm := hp.trans hpq)
    calc
      |S (q + 1) - S p| = |(S (q + 1) - S q) + (S q - S p)| := by
        congr 1
        ring
      _ ≤ |S (q + 1) - S q| + |S q - S p| := abs_add_le _ _
      _ ≤ 16 * Real.log (q + 1 : ℕ) + 16 * ((q - p : ℕ) : ℝ) * Real.log (q + 1 : ℕ) :=
        add_le_add hstep (ih.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      _ = _ := by
        have hcast : ((q + 1 - p : ℕ) : ℝ) = ((q - p : ℕ) : ℝ) + 1 := by
          rw [show q + 1 - p = (q - p) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        ring

private theorem clipped_log_of_le {p q j : ℕ} (hp : 0 < p) (hpj : p ≤ j) (hjq : j ≤ q) :
    clippedLogEndpoint (Real.log p) (Real.log q) j = Real.log j := by
  unfold clippedLogEndpoint
  rw [min_eq_right (Real.log_le_log (Nat.cast_pos.mpr (hp.trans_le hpj)) (Nat.cast_le.mpr hjq)),
    max_eq_right (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpj))]

private theorem sum_weight_steps (w : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ j ∈ Ico p q, (w j - w (j + 1)) = w p - w q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih => rw [sum_Ico_succ_top hpq, ih]; ring

private theorem area_le_of_cell_bound (a : ℕ → ℝ) {p q : ℕ} {H : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hH : 0 ≤ H) (hbound : ∀ j ∈ Ico p q, a j ≤ H) :
    positiveAreaCellSum a (1/2) (Real.log p) (Real.log q) ≤
      H * ((Real.log q - Real.log p) / Real.sqrt p) := by
  let w (j : ℕ) := Real.exp (-(1/2 : ℝ) * Real.log j)
  have hweight (j : ℕ) (hpj : p ≤ j) (hjq : j ≤ q) :
      Real.exp (-(1/2 : ℝ) * clippedLogEndpoint (Real.log p) (Real.log q) j) = w j := by
    rw [clipped_log_of_le hp hpj hjq]
  have hW : 2 * (w p - w q) ≤ (Real.log q - Real.log p) / Real.sqrt p := by
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hwp : w p = (Real.sqrt p)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp', ← Real.exp_neg]
      unfold w
      congr 1
      ring
    have hq : w q = w p * Real.exp (-(1/2 : ℝ) * (Real.log q - Real.log p)) := by
      dsimp only [w]
      rw [← Real.exp_add]
      congr 1
      ring
    have he := Real.add_one_le_exp (-(1/2 : ℝ) * (Real.log q - Real.log p))
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ w p from Real.exp_nonneg _)
    rw [← hq] at hb
    rw [div_eq_mul_inv, ← hwp]
    linarith only [hb]
  have hmul (j : ℕ) (hj : j ∈ Ico p q) :
      max (a j) 0 / (1/2 : ℝ) *
          (Real.exp (-(1/2 : ℝ) * clippedLogEndpoint (Real.log p) (Real.log q) j) -
            Real.exp (-(1/2 : ℝ) * clippedLogEndpoint (Real.log p) (Real.log q) (j+1))) ≤
        2 * H * (w j - w (j+1)) := by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
    rw [hweight _ hlo hhi.le, hweight _ (by omega) (by omega)]
    have hjPos : (0 : ℝ) < j := Nat.cast_pos.mpr (hp.trans_le hlo)
    have hjLog := Real.log_le_log hjPos (Nat.cast_le.mpr (Nat.le_succ j))
    have hw : 0 ≤ w j - w (j + 1) := by
      apply sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
      linarith only [hjLog]
    apply mul_le_mul_of_nonneg_right _ hw
    have h := max_le (hbound j hj) hH
    linarith only [h]
  rw [positiveAreaCellSum, Real.exp_log (Nat.cast_pos.mpr hp),
    Real.exp_log (Nat.cast_pos.mpr (hp.trans_le hpq)), Nat.floor_natCast, Nat.ceil_natCast]
  calc
    _ ≤ ∑ j ∈ Ico p q, 2 * H * (w j - w (j + 1)) := sum_le_sum hmul
    _ = H * (2 * (w p - w q)) := by rw [← mul_sum, sum_weight_steps w hpq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW hH

/-- On every integer block the smaller of the two actual rectified areas is
bounded by the score's possible change from its initial value. -/
theorem min_signed_areas_integer_bound {p q : ℕ} (hp : 46 ≤ p) (hpq : p ≤ q) :
    min (closedPrimeArea (Real.log p) (Real.log q))
      (positiveAreaCellSum (fun j ↦ -S j) (1/2) (Real.log p) (Real.log q)) ≤
      (16 * ((q - p : ℕ) : ℝ) * Real.log q) * ((Real.log q - Real.log p) / Real.sqrt p) := by
  let H := 16 * ((q - p : ℕ) : ℝ) * Real.log q
  have hH : 0 ≤ H := mul_nonneg (by positivity) (Real.log_natCast_nonneg q)
  have hosc (j : ℕ) (hj : j ∈ Ico p q) : |S j - S p| ≤ H := by
    obtain ⟨hpj, hjq⟩ := mem_Ico.mp hj
    apply (historical_cell_oscillation_le hp hpj).trans
    apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Nat.cast_le.mpr (Nat.sub_le_sub_right hjq.le p)
    · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hjq.le)
    · exact Real.log_natCast_nonneg j
    · positivity
  have hp0 : 0 < p := by omega
  rcases le_total 0 (S p) with hs | hs
  · apply (min_le_right _ _).trans (area_le_of_cell_bound (fun j ↦ -S j) hp0 hpq hH ?_)
    intro j hj
    have h := (neg_le_abs (S j - S p)).trans (hosc j hj)
    linarith only [h, hs]
  · rw [← positiveArea_eq_closedPrimeArea]
    apply (min_le_left _ _).trans (area_le_of_cell_bound S hp0 hpq hH ?_)
    intro j hj
    have h := (le_abs_self (S j - S p)).trans (hosc j hj)
    linarith only [h, hs]

/-- A block of length at most two square roots has a logarithmic bound on its
smaller signed area, with the explicit constant thirty-two. -/
theorem min_signed_areas_short_integer_block {p q : ℕ} (hp : 46 ≤ p) (hpq : p ≤ q)
    (hgap : ((q - p : ℕ) : ℝ) ≤ 2 * Real.sqrt p) :
    min (closedPrimeArea (Real.log p) (Real.log q))
      (positiveAreaCellSum (fun j ↦ -S j) (1/2) (Real.log p) (Real.log q)) ≤
      32 * Real.log q * (Real.log q - Real.log p) := by
  refine (min_signed_areas_integer_bound hp hpq).trans ?_
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hroot := Real.sqrt_pos.mpr hp0
  have hlog := Real.log_le_log hp0 (Nat.cast_le.mpr hpq)
  have hprod : 0 ≤ Real.log q * (Real.log q - Real.log p) :=
    mul_nonneg (Real.log_natCast_nonneg q) (sub_nonneg.mpr hlog)
  rw [show (16 * ((q - p : ℕ) : ℝ) * Real.log q) * ((Real.log q - Real.log p) / Real.sqrt p) =
    (16 * (((q - p : ℕ) : ℝ) / Real.sqrt p)) * (Real.log q * (Real.log q - Real.log p)) by ring]
  have hratio := (div_le_iff₀ hroot).mpr hgap
  calc
    _ ≤ 32 * (Real.log q * (Real.log q - Real.log p)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hratio]) hprod
    _ = _ := by ring

/-- The smaller areas of the selected short blocks are summable on a monotone
integer partition. The selected indices may omit any long blocks. -/
theorem sum_min_signed_areas_short_integer_blocks (g : ℕ → ℕ) (hg : Monotone g)
    (hfirst : 46 ≤ g 0) (n : ℕ) (short : Finset ℕ) (hsubset : short ⊆ range n)
    (hgap : ∀ i ∈ short, ((g (i + 1) - g i : ℕ) : ℝ) ≤ 2 * Real.sqrt (g i)) :
    (∑ i ∈ short,
      min (closedPrimeArea (Real.log (g i)) (Real.log (g (i + 1))))
        (positiveAreaCellSum (fun j ↦ -S j) (1/2) (Real.log (g i)) (Real.log (g (i + 1))))) ≤
      32 * Real.log (g n) * (Real.log (g n) - Real.log (g 0)) := by
  have hgood (i : ℕ) : 46 ≤ g i := hfirst.trans (hg (Nat.zero_le i))
  let l (i : ℕ) := Real.log (g i)
  have hmono : Monotone l := fun i j hij ↦
    Real.log_le_log (Nat.cast_pos.mpr ((by decide : 0 < 46).trans_le (hgood i)))
      (Nat.cast_le.mpr (hg hij))
  have hwidth (i : ℕ) : 0 ≤ l (i + 1) - l i := sub_nonneg.mpr (hmono (Nat.le_succ i))
  have htotal (k : ℕ) : ∑ i ∈ range k, (l (i + 1) - l i) = l k - l 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  calc
    _ ≤ ∑ i ∈ short, 32 * l n * (l (i + 1) - l i) := by
      apply sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp (hsubset hi))
      apply (min_signed_areas_short_integer_block (hgood i) (hg (Nat.le_succ i)) (hgap i hi)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono hi') (by norm_num)) (hwidth i)
    _ ≤ ∑ i ∈ range n, 32 * l n * (l (i + 1) - l i) :=
      sum_le_sum_of_subset_of_nonneg hsubset fun i _ _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (hwidth i)
    _ = _ := by rw [← mul_sum, htotal]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.abs_good_prime_score_le
#print axioms FieldTarget.MinimalCompositum.abs_historical_cell_step_le
#print axioms FieldTarget.MinimalCompositum.min_signed_areas_integer_bound
#print axioms FieldTarget.MinimalCompositum.min_signed_areas_short_integer_block
#print axioms FieldTarget.MinimalCompositum.sum_min_signed_areas_short_integer_blocks
