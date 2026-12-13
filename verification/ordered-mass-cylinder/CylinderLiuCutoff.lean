import CylinderGreenTrajectory
import Discriminant23CutoffAudit

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset RampPrimeWindow
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section

/-- The same signed quaternion coefficient used by the allocation has
exactly the von Mangoldt coefficient needed by the Liu ramp. Higher
prime powers are absent on both sides. -/
theorem signed_coefficient_vonMangoldt (P : PlaceChoices) (n : ℕ) :
    Λ n * signedPrimeCoefficient P n = discriminant23PrimeLogWeight n := by
  by_cases hn : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hn, mul_comm,
      signedPrimeCoefficient_mul_log P]
  · have hz : signedPrimeCoefficient P n = 0 := by
      simp [signedPrimeCoefficient,hn]
    rw [← signedPrimeCoefficient_mul_log P n,hz, mul_zero, zero_mul]

/-- Identify the existing actual class potential, including its sign
and factor of two. No new continuation or smoothing hypothesis. -/
theorem class_cutoff_potential_eq_signed_ramp (P : PlaceChoices) {x : ℝ}
    (hx : 0 < x) :
    classPrimeCutoffPotential x =
      -2 * normalizedCenteredRamp (signedPrimeCoefficient P) 0 x := by
  unfold classPrimeCutoffPotential
  change -2 * normalizedCenteredRamp
    (fun n => -(-discriminant23PrimeLogWeight n / Λ n)) 0 x = _
  have hcoeff (n : ℕ) :
      Λ n * (-(-discriminant23PrimeLogWeight n / Λ n)) =
        discriminant23PrimeLogWeight n := by
    by_cases hn : n.Prime
    · have hlog : Real.log (n:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hn, neg_div, neg_neg,
        mul_div_cancel₀ _ hlog]
    · have hz : discriminant23PrimeLogWeight n = 0 := by
        rw [← signedPrimeCoefficient_mul_log P n]
        simp [signedPrimeCoefficient,hn]
      simp [hz]
  rw [normalizedCenteredRamp_eq_sum _ _ hx, normalizedCenteredRamp_eq_sum _ _ hx]
  simp only [hcoeff,signed_coefficient_vonMangoldt]

def cylinderCutoffPotential (P : PlaceChoices) (n : ℕ) : ℝ :=
  normalizedCenteredRamp (signedPrimeCoefficient P) 0 (n:ℝ)

def cutoffKernel (n j : ℕ) : ℝ :=
  max (1/(j:ℝ) - 1/(n:ℝ)) 0

theorem cylinder_cutoff_potential_read (P : PlaceChoices) (n : ℕ) (hn : 0 < n) :
    cylinderCutoffPotential P n =
      ∑ j ∈ range (n+1), discriminant23PrimeLogWeight j * cutoffKernel n j := by
  unfold cylinderCutoffPotential
  rw [normalizedCenteredRamp_eq_sum _ _ (Nat.cast_pos.mpr hn)]
  simp only [Nat.floor_natCast,sub_zero,signed_coefficient_vonMangoldt,cutoffKernel]

theorem cutoff_kernel_self (n : ℕ) : cutoffKernel n n = 0 := by
  simp [cutoffKernel]

/-- Between consecutive positive integer cutoffs no interior integer
enters the ramp. Every already present nonzero index changes by the
same reciprocal increment. -/
theorem cutoff_kernel_integer_step {n j : ℕ} (hn : 0 < n)
    (hj : 0 < j) (hjn : j ≤ n) :
    cutoffKernel (n+1) j - cutoffKernel n j =
      1 / ((n:ℝ)*((n+1:ℕ):ℝ)) := by
  have hjp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn1p : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hl : 1/(n:ℝ) ≤ 1/(j:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hjp (Nat.cast_le.mpr hjn)
  have hh : 1/((n+1:ℕ):ℝ) ≤ 1/(j:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hjp
      (Nat.cast_le.mpr (hjn.trans (Nat.le_succ n)))
  unfold cutoffKernel
  rw [max_eq_left (sub_nonneg.mpr hh),max_eq_left (sub_nonneg.mpr hl)]
  push_cast at hn1p ⊢
  field_simp [hnp.ne',hn1p.ne',hjp.ne'] <;> ring

/-- Exact hard-prefix recovery from adjacent integer readings of Liu's
normalized ramp. The newly entering index has zero ramp weight. -/
theorem cylinder_cutoff_integer_step (P : PlaceChoices) (n : ℕ) (hn : 0 < n) :
    cylinderCutoffPotential P (n+1) - cylinderCutoffPotential P n =
      unshiftedDiscrepancy (n+1) / ((n:ℝ)*((n+1:ℕ):ℝ)) := by
  rw [cylinder_cutoff_potential_read P (n+1) (Nat.zero_lt_succ n),
    cylinder_cutoff_potential_read P n hn]
  rw [Finset.sum_range_succ,cutoff_kernel_self,mul_zero,add_zero,
    ← Finset.sum_sub_distrib]
  rw [unshifted_discrepancy_eq_signed_prefix P (n+1),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [signedPrimeCoefficient_mul_log P j,← mul_sub]
  by_cases h0 : j=0
  · subst j
    have hz : discriminant23PrimeLogWeight 0 = 0 := by
      rw [← signedPrimeCoefficient_mul_log P 0]
      simp
    rw [hz,zero_mul,zero_div]
  · rw [cutoff_kernel_integer_step hn (Nat.pos_of_ne_zero h0)
      (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring

theorem class_cutoff_integer_drop (P : PlaceChoices) (n : ℕ) (hn : 0 < n) :
    classPrimeCutoffPotential (n:ℝ) - classPrimeCutoffPotential ((n+1:ℕ):ℝ) =
      2 * (unshiftedDiscrepancy (n+1) / ((n:ℝ)*((n+1:ℕ):ℝ))) := by
  rw [class_cutoff_potential_eq_signed_ramp P (Nat.cast_pos.mpr hn),
    class_cutoff_potential_eq_signed_ramp P
      (Nat.cast_pos.mpr (Nat.zero_lt_succ n))]
  have h := cylinder_cutoff_integer_step P n hn
  unfold cylinderCutoffPotential at h
  linarith only [h]

/-- The class potential is normalized by minus two. Its adjacent drop
recovers the allocation's exact hard prefix with this factor. -/
def classCutoffEndpoint (n : ℕ) : ℝ :=
  ((n:ℝ)*((n+1:ℕ):ℝ))/2 *
    (classPrimeCutoffPotential (n:ℝ) - classPrimeCutoffPotential ((n+1:ℕ):ℝ))

theorem class_cutoff_endpoint_eq (P : PlaceChoices) (n : ℕ) (hn : 0 < n) :
    classCutoffEndpoint n = unshiftedDiscrepancy (n+1) := by
  rw [classCutoffEndpoint,class_cutoff_integer_drop P n hn]
  have hnR : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn1R : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp [hnR,hn1R] <;> ring

/-- The two hard dyadic endpoints are exactly recovered by four
adjacent normalized Liu potential readings. -/
theorem cell_interval_eq_liu_readings (P : PlaceChoices) (k : ℕ)
    (hk : 2 ≤ k) :
    cellInterval k =
      (min (classCutoffEndpoint (k/2)) (classCutoffEndpoint k),
        max (classCutoffEndpoint (k/2)) (classCutoffEndpoint k)) := by
  unfold cellInterval crossingInterval
  rw [class_cutoff_endpoint_eq P (k/2) (by omega),
    class_cutoff_endpoint_eq P k (by omega)]

/-- A historical relative score uses twice the coefficient of our
allocation. Preserve that factor in its norm-witness condition. -/
theorem relative_prefix_eq_discrepancy (P : PlaceChoices) (n : ℕ) :
    (∑ p ∈ range (n+1), relativeGoodPrimeScore F23 L23 p) =
      2*unshiftedDiscrepancy (n+1) := by
  rw [unshifted_discrepancy_eq_signed_prefix P (n+1),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [relativeGoodPrimeScore_eq_twice_classLogWeight,
    signedPrimeCoefficient_mul_log P]

theorem class_norm_witness_iff_discrepancy (P : PlaceChoices) (n : ℕ) (B : ℝ) :
    HasClassPrimeNormWitness n (2*B) ↔ unshiftedDiscrepancy (n+1) ≤ B := by
  rw [classPrimeNormWitness_iff_prefix_le,relative_prefix_eq_discrepancy P]
  constructor <;> intro h <;> linarith only [h]

/-- Directly reuse the historical Liu cutoff audit to pass from the
hard allocation prefix to its smoothed dyadic potential drop. -/
theorem class_cutoff_drop_le_of_discrepancy (P : PlaceChoices) {x B : ℝ}
    (hx : 1 ≤ x)
    (hD : ∀ n : ℕ, ⌊x⌋₊ ≤ n → n ≤ ⌊2*x⌋₊ →
      unshiftedDiscrepancy (n+1) ≤ B) :
    classPrimeCutoffPotential x - classPrimeCutoffPotential (2*x) ≤ B/x := by
  have h := classPrimeCutoffDrop_le_of_word_norms hx
    (fun n hlo hhi => (class_norm_witness_iff_discrepancy P n B).2 (hD n hlo hhi))
  calc
    _ ≤ (2*B)/(2*x) := h
    _ = B/x := by
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
      field_simp [hx0] <;> ring

end
end PrimeHorn.PrimePair

#print axioms PrimeHorn.PrimePair.signed_coefficient_vonMangoldt
#print axioms PrimeHorn.PrimePair.class_cutoff_potential_eq_signed_ramp
#print axioms PrimeHorn.PrimePair.cylinder_cutoff_potential_read
#print axioms PrimeHorn.PrimePair.cutoff_kernel_self
#print axioms PrimeHorn.PrimePair.cutoff_kernel_integer_step
#print axioms PrimeHorn.PrimePair.cylinder_cutoff_integer_step
#print axioms PrimeHorn.PrimePair.class_cutoff_integer_drop
#print axioms PrimeHorn.PrimePair.class_cutoff_endpoint_eq
#print axioms PrimeHorn.PrimePair.cell_interval_eq_liu_readings
#print axioms PrimeHorn.PrimePair.relative_prefix_eq_discrepancy
#print axioms PrimeHorn.PrimePair.class_norm_witness_iff_discrepancy
#print axioms PrimeHorn.PrimePair.class_cutoff_drop_le_of_discrepancy
