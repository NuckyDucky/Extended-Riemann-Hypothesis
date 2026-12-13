import DiskMatrixTest

/-!
# Finite precision for the disk matrix test

Each error allowance is attached to a Taylor coefficient, before multiplication
by the proposed inverse. Only entries of index less than m are constrained.
-/

namespace FieldTarget.DiskMatrix

open Metric Finset

noncomputable section

variable {d m : ℕ} {a a' : ℕ → ℂ} {e : ℕ → ℝ} {r R B B' : ℝ}

/-- The propagated error in the measured rows, with no charge for omitted rows. -/
def noise (b : Fin d → ℚ × ℚ) (e : ℕ → ℝ) (r : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, r^i * ∑ j ∈ range (i+1), ‖column b j‖ * e (i-j)

theorem abs_residual_sub_le_noise (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r)
    (he : ∀ i < m, ‖a i - a' i‖ ≤ e i) :
    |residual a b r m - residual a' b r m| ≤ noise b e r m := by
  rw [residual, residual, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hr i), mul_comm]
  refine mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _ |>.trans ?_) (pow_nonneg hr i)
  rw [sub_sub_sub_cancel_right, row, row, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ ((Nat.sub_le _ _).trans_lt (mem_range.mp hi)))
    (norm_nonneg _)

/-- The same estimate for the full score, allowing a change of the circle bound. -/
theorem abs_score_sub_le_noise (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (hrR : r < R)
    (he : ∀ i < m, ‖a i - a' i‖ ≤ e i) (B B' : ℝ) :
    |score a b r R B m - score a' b r R B' m| ≤
      noise b e r m + tail (cap b R * |B - B'|) r R m := by
  have hR := hr.trans_lt hrR
  have hc : 0 ≤ cap b R := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hq := pow_nonneg (div_nonneg hr hR.le) m
  have hd := sub_nonneg.mpr ((div_lt_one hR).mpr hrR).le
  rw [score, score, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add (abs_residual_sub_le_noise b hr he) ?_)
  rw [tail, tail, tail, ← sub_div, ← sub_mul, add_sub_add_right_eq_sub, ← mul_sub,
    abs_div, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hq, abs_of_nonneg hd]

/-- A certified upper enclosure for B is already charged in the approximate score. -/
theorem score_le_add_noise (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (hrR : r < R)
    (he : ∀ i < m, ‖a i - a' i‖ ≤ e i) (hB : B ≤ B') :
    score a b r R B m ≤ score a' b r R B' m + noise b e r m := by
  have hR := hr.trans_lt hrR
  have hc : 0 ≤ cap b R := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hres := sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_residual_sub_le_noise b hr he))
  rw [score, score, add_comm _ (noise b e r m), ← add_assoc]
  refine add_le_add hres ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hB hc) 1)
      (pow_nonneg (div_nonneg hr hR.le) m))
    (sub_nonneg.mpr ((div_lt_one hR).mpr hrR).le)

private theorem column_prefix_le_cap (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (m : ℕ) :
    ∑ j ∈ range m, ‖column b j‖ * r ^ j ≤ cap b r := by
  let f := fun j => ‖column b j‖ * r ^ j
  have hcap : cap b r = ∑ j ∈ range d, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [f, column, cap]
  rw [hcap]
  rcases le_total m d with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
  · refine (sum_subset (range_mono h) (f := f) ?_).symm.le
    intro j _ hj
    simp [f, column, show ¬ j < d from mt mem_range.mpr hj]

/-- Enlarging the triangle of products to a rectangle separates the two factors. -/
theorem noise_le_cap_mul (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (he : ∀ i < m, 0 ≤ e i) :
    noise b e r m ≤ cap b r * ∑ i ∈ range m, e i * r ^ i := by
  let f := fun j => ‖column b j‖ * r ^ j
  let g := fun k => e k * r ^ k
  have hg : ∀ k ∈ range m, 0 ≤ g k :=
    fun k hk => mul_nonneg (he k (mem_range.mp hk)) (pow_nonneg hr _)
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range (i+1), f j * g (i-j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hp : r ^ j * r ^ (i-j) = r ^ i := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      unfold f g
      rw [← hp]
      ring
    _ = ∑ j ∈ range m, ∑ k ∈ range (m-j), f j * g k :=
      sum_range_diag_flip m (fun j k => f j * g k)
    _ ≤ (∑ j ∈ range m, f j) * ∑ k ∈ range m, g k := by
      rw [sum_mul_sum]
      refine sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.sub_le _ _)) (fun k hk _ => ?_)
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (hg k hk)
    _ ≤ _ := mul_le_mul_of_nonneg_right (column_prefix_le_cap b hr m) (sum_nonneg hg)

theorem score_le_add_cap_mul (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (hrR : r < R)
    (he : ∀ i < m, ‖a i - a' i‖ ≤ e i) (hB : B ≤ B') :
    score a b r R B m ≤ score a' b r R B' m + cap b r * ∑ i ∈ range m, e i * r ^ i :=
  (score_le_add_noise b hr hrR he hB).trans
    (add_le_add le_rfl (noise_le_cap_mul b hr fun i hi => (norm_nonneg _).trans (he i hi)))

/-- A passing test using enclosed jets certifies the original analytic function. -/
theorem no_zero_of_noise {F : ℂ → ℂ} {c : ℂ}
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (hB : ∀ w ∈ sphere c R, ‖F w‖ ≤ B) (hr : 0 ≤ r) (hrR : r < R)
    (he : ∀ i < m, ‖jet F c i - a' i‖ ≤ e i) {b : Fin d → ℚ × ℚ}
    (h : score a' b r R B m + noise b e r m < 1) :
    ∀ z ∈ closedBall c r, F z ≠ 0 :=
  no_zero hF hB hrR ((score_le_add_noise b hr hrR he le_rfl).trans_lt h)

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.abs_residual_sub_le_noise
#print axioms FieldTarget.DiskMatrix.abs_score_sub_le_noise
#print axioms FieldTarget.DiskMatrix.score_le_add_noise
#print axioms FieldTarget.DiskMatrix.noise_le_cap_mul
#print axioms FieldTarget.DiskMatrix.score_le_add_cap_mul
#print axioms FieldTarget.DiskMatrix.no_zero_of_noise
