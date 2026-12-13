import SignedPrimePairCells

/-! The diagonal contribution of the actual split-prime weights costs at most
a cubic polynomial on a fixed relative log window. The remaining sum keeps
the signs of all products between distinct primes. -/

namespace FieldTarget.PrimePairs

open DyadicPrimeWindow Finset Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea
open private cellIndices_card from DedekindCenteredPrimeArea

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def degreeSum : ℝ := (Module.finrank ℚ K : ℝ) + (Module.finrank ℚ L : ℝ)

theorem mark_bound (p : ℕ) : |degreeMark K p - degreeMark L p| ≤ degreeSum K L := by
  have hK : 0 ≤ (Module.finrank ℚ K : ℝ) := by positivity
  have hL : 0 ≤ (Module.finrank ℚ L : ℝ) := by positivity
  unfold degreeMark degreeSum
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem diagonal_bound {U V : ℝ} (hU : 0 ≤ U) {m : ℕ} (hm : m ∈ cells U V) :
    Real.exp (-clippedLogEndpoint U V m) * diagonal (weight K L) m ≤ (degreeSum K L * V)^2 := by
  obtain ⟨hm1,ht,hcut,_⟩ := clip_bounds hU hm
  have large : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hcard : ((shell m).card : ℝ) ≤ (m : ℝ) := by
    apply Nat.cast_le.mpr
    refine (card_filter_le _ _).trans ?_
    rw [cellIndices_card]
    exact Nat.sub_le _ _
  have hd : 0 ≤ degreeSum K L := by unfold degreeSum; positivity
  have hsum : diagonal (weight K L) m ≤ (m : ℝ) * (degreeSum K L * V)^2 := by
    have hb (p : ℕ) (hp : p ∈ shell m) : (weight K L p)^2 ≤ (degreeSum K L * V)^2 := by
      have hpm := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
      have hpe := (mem_filter.mp hp).2
      have hl := (Real.log_le_log (Nat.cast_pos.mpr hpe.pos) (Nat.cast_le.mpr hpm)).trans ht
      have hx : |weight K L p| ≤ degreeSum K L * V := by
        rw [weight, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
        exact mul_le_mul (mark_bound K L p) hl (Real.log_natCast_nonneg p) hd
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hc := (Real.log_le_iff_le_exp large).mp hcut
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- Ordered distinct prime pairs, integrated only over their shared cells. -/
def pairIntegral (a : ℕ → ℝ) (U V : ℝ) : ℝ :=
  ∑ m ∈ cells U V, mass U V m * distinct a m

theorem area_bound {U V : ℝ} (hU : 0 ≤ U) (huv : U ≤ V) :
    positiveAreaCellSum (score (weight K L)) (1/2) U V ≤
      (1/2 + (degreeSum K L * V)^2) * (V-U) + pairIntegral (weight K L) U V := by
  have cell (m : ℕ) (hm : m ∈ cells U V) :
      max (score (weight K L) m) 0 / (1/2 : ℝ) *
        (Real.exp (-(1/2:ℝ) * clippedLogEndpoint U V m) -
          Real.exp (-(1/2:ℝ) * clippedLogEndpoint U V (m+1))) ≤
      (1/2 + (degreeSum K L * V)^2) * width U V m +
        mass U V m * distinct (weight K L) m := by
    have hw := (clip_bounds hU hm).2.2.2
    have hd : 0 ≤ diagonal (weight K L) m := sum_nonneg fun p _ => sq_nonneg _
    have h : mass U V m * diagonal (weight K L) m ≤ (degreeSum K L * V)^2 * width U V m := by
      refine (mul_le_mul_of_nonneg_right (mass_le U V m) hd).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (diagonal_bound K L hU hm) hw
    refine (cell_young (sub_nonneg.mp hw) (score (weight K L) m)).trans ?_
    rw [split_square]
    change width U V m / 2 + mass U V m *
      (diagonal (weight K L) m + distinct (weight K L) m) ≤ _
    linarith
  unfold pairIntegral
  rw [← total_width hU huv, mul_sum, ← sum_add_distrib]
  exact sum_le_sum cell

/-- Only the distinct-pair sum appears in this sufficient input. Negative
cross-terms are retained before summing the cells. -/
def PairBudget (a : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    pairIntegral a U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem absorb_diagonal (D δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ U : ℝ in atTop, (1/2 + (D * ((1+δ)*U))^2) * ((1+δ)*U-U) +
      Real.exp (κ/2*U) ≤ Real.exp (κ*U) := by
  let C := (1/2 + (D * (1+δ))^2)*δ
  have lil : (fun U : ℝ => C * U^3) =o[atTop] fun U => Real.exp (κ/2 * U) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(3 : ℕ)) (show 0 < κ/2 by positivity)).const_mul_left C
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2/κ),
    lil.bound (by norm_num : (0:ℝ) < 1)] with U hu hu' hb
  have h1 : C*U^3 ≤ Real.exp (κ/2*U) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb)
  have h2 : 2 ≤ Real.exp (κ/2*U) := by
    have t := (div_le_iff₀ hk).mp hu'
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  have h3 : (1/2 + (D * ((1+δ)*U))^2) * ((1+δ)*U-U) ≤ C * U^3 := by
    unfold C
    have hU : 0 ≤ U := by linarith
    have he : 0 ≤ δ * U * (U^2-1) := mul_nonneg (mul_nonneg hd.le hU) (by nlinarith)
    linarith only [he]
  calc
    _ ≤ Real.exp (κ/2*U) * Real.exp (κ/2*U) := by nlinarith only [h3,h1,h2]
    _ = Real.exp (κ*U) := by rw [← Real.exp_add]; congr 1; ring

theorem relative_area_of_pairs [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (h : PairBudget (weight K L)) : CofinalPositiveCellArea (relativeNonsplitPrimeCellScore K L) := by
  apply (cofinalRelativeNonsplitArea_iff_splitDifference K L).mpr
  simp_rw [← degree_score K L]
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h (κ/2) (by linarith) (by linarith)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (absorb_diagonal (degreeSum K L) δ κ hd hk)
  refine ⟨δ, hd, fun t => ?_⟩
  obtain ⟨U,hU,hp⟩ := g (max (max t b) 0)
  have ht := (le_max_left (max t b) _).trans hU
  have hz := (le_max_right (max t b) _).trans hU
  refine ⟨U,(le_max_left t _).trans ht,hz,?_⟩
  have hle : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hz]
  exact (area_bound K L hz hle).trans ((add_le_add le_rfl hp).trans
    (hb U ((le_max_right t _).trans ht)))

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.mark_bound
#print axioms FieldTarget.PrimePairs.diagonal_bound
#print axioms FieldTarget.PrimePairs.area_bound
#print axioms FieldTarget.PrimePairs.absorb_diagonal
#print axioms FieldTarget.PrimePairs.relative_area_of_pairs
