import DiskMatrixRational

/-!
# Simultaneous dyadic enclosures for a finite list of Taylor coefficients

Round the real and imaginary coordinates down on the same grid, and round
a supplied radius up before widening it by two grid steps. The increase
in propagated error tends to zero with the grid size.
-/

namespace FieldTarget.DiskMatrix

open Filter Finset
open scoped Topology

variable {d m : ℕ} {r ε : ℝ}

/-- Width of a cell of the dyadic grid. -/
def dyadicStep (n : ℕ) : ℚ := (1/2)^n

noncomputable section

def dyadicDown (n : ℕ) (x : ℝ) : ℚ :=
  (⌊x / (dyadicStep n : ℝ)⌋ : ℚ) * dyadicStep n

def dyadicPoint (n : ℕ) (z : ℂ) : ℚ × ℚ :=
  (dyadicDown n z.re, dyadicDown n z.im)

def dyadicCenters (m : ℕ) (v : ℕ → ℂ) (n : ℕ) : Fin m → ℚ × ℚ :=
  fun i => dyadicPoint n (v i.val)

def dyadicRadii (m : ℕ) (g : ℕ → ℝ) (n : ℕ) : Fin m → ℚ :=
  fun i => -dyadicDown n (-g i.val) + 2 * dyadicStep n

theorem dyadic_down_bounds (n : ℕ) (x : ℝ) :
    (dyadicDown n x : ℝ) ≤ x ∧ |x - (dyadicDown n x : ℝ)| ≤ (dyadicStep n : ℝ) := by
  have ht : 0 < (dyadicStep n : ℝ) := by unfold dyadicStep; positivity
  have hl := (le_div_iff₀ ht).mp (Int.floor_le (x / (dyadicStep n : ℝ)))
  have hu := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x / (dyadicStep n : ℝ)))
  unfold dyadicDown
  push_cast
  refine ⟨hl, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem dyadic_point_bound (n : ℕ) (z : ℂ) :
    ‖z - value (dyadicPoint n z)‖ ≤ 2 * (dyadicStep n : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simpa [dyadicPoint, value] using add_le_add (dyadic_down_bounds n z.re).2
    (dyadic_down_bounds n z.im).2

theorem dyadic_encloses (m : ℕ) (v : ℕ → ℂ) (g : ℕ → ℝ) (n i : ℕ) (hi : i < m) :
    g i + ‖v i - column (dyadicCenters m v n) i‖ ≤ allow (dyadicRadii m g n) i ∧
    allow (dyadicRadii m g n) i ≤ g i + 3 * (dyadicStep n : ℝ) := by
  have hp := dyadic_point_bound n (v i)
  have hl := (dyadic_down_bounds n (-g i)).1
  have hu := (le_abs_self _).trans (dyadic_down_bounds n (-g i)).2
  rw [column, dite_eq_left hi, allow, dite_eq_left hi]
  simp only [dyadicRadii, dyadicCenters]
  push_cast
  constructor <;> linarith

theorem noise_mono (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) {e g : ℕ → ℝ}
    (h : ∀ i < m, e i ≤ g i) :
    noise b e r m ≤ noise b g r m := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_)
    (pow_nonneg hr i)
  exact mul_le_mul_of_nonneg_left (h _ ((Nat.sub_le _ _).trans_lt (mem_range.mp hi)))
    (norm_nonneg _)

theorem noise_add_const (b : Fin d → ℚ × ℚ) (g : ℕ → ℝ) (r t : ℝ) (m : ℕ) :
    noise b (fun i => g i + t) r m =
      noise b g r m + noise b (fun _ => 1) r m * t := by
  rw [noise, noise, noise, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← mul_add, sum_mul, ← sum_add_distrib]
  simp only [mul_one, mul_add]

/-- All sufficiently fine grids work simultaneously for every measured row.
The fixed input errors g are charged only once in the bound on the new noise. -/
theorem eventually_dyadic_boxes (m : ℕ) (v : ℕ → ℂ) (g : ℕ → ℝ)
    (b : Fin d → ℚ × ℚ) (hr : 0 ≤ r) (hε : 0 < ε) (hg : ∀ i < m, 0 ≤ g i) :
    ∀ᶠ n in atTop,
      (∀ i, 0 ≤ dyadicRadii m g n i) ∧
      (∀ i < m, g i + ‖v i - column (dyadicCenters m v n) i‖ ≤ allow (dyadicRadii m g n) i) ∧
      noise b (allow (dyadicRadii m g n)) r m < noise b g r m + ε := by
  have hstep : Tendsto (fun n => (dyadicStep n : ℝ)) atTop (𝓝 0) := by
    simpa [dyadicStep] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  have hs : Tendsto (fun n => noise b (fun _ => 1) r m * (3 * (dyadicStep n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (hstep.const_mul 3).const_mul (noise b (fun _ => 1) r m)
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with n hn
  refine ⟨?_, fun i hi => (dyadic_encloses m v g n i hi).1, ?_⟩
  · intro i
    have h := (add_nonneg (hg i.val i.isLt) (norm_nonneg _)).trans
      (dyadic_encloses m v g n i.val i.isLt).1
    rw [allow, dite_eq_left i.isLt] at h
    exact_mod_cast h
  · refine (noise_mono b hr (fun i hi => (dyadic_encloses m v g n i hi).2)).trans_lt ?_
    rw [noise_add_const]
    exact add_lt_add_right hn _

/-- For exact input, a single common error of two grid steps suffices. -/
theorem eventually_common_boxes (m : ℕ) (u : ℕ → ℂ) (b : Fin d → ℚ × ℚ)
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ i, 0 ≤ (fun _ : Fin m => 2 * dyadicStep n) i) ∧
      (∀ i < m, ‖u i - column (dyadicCenters m u n) i‖ ≤
        allow (fun _ : Fin m => 2 * dyadicStep n) i) ∧
      noise b (allow (fun _ : Fin m => 2 * dyadicStep n)) r m < ε := by
  have hz : noise b (fun _ => 0) r m = 0 := by simp [noise]
  have he (n : ℕ) : dyadicRadii m (fun _ => 0) n = (fun _ : Fin m => 2 * dyadicStep n) := by
    funext i
    simp [dyadicRadii, dyadicDown]
  simpa only [he, hz, zero_add] using
    eventually_dyadic_boxes m u (fun _ => 0) b hr hε (fun _ _ => le_rfl)

theorem exists_boxes (m : ℕ) (u : ℕ → ℂ) (b : Fin d → ℚ × ℚ)
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ a : Fin m → ℚ × ℚ, ∃ e : Fin m → ℚ,
      (∀ i, 0 ≤ e i) ∧ (∀ i < m, ‖u i - column a i‖ ≤ allow e i) ∧
      noise b (allow e) r m < ε := by
  obtain ⟨n, hn⟩ := (eventually_common_boxes m u b hr hε).exists
  exact ⟨dyadicCenters m u n, fun _ => 2 * dyadicStep n, hn⟩

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.dyadic_down_bounds
#print axioms FieldTarget.DiskMatrix.dyadic_point_bound
#print axioms FieldTarget.DiskMatrix.dyadic_encloses
#print axioms FieldTarget.DiskMatrix.noise_mono
#print axioms FieldTarget.DiskMatrix.noise_add_const
#print axioms FieldTarget.DiskMatrix.eventually_dyadic_boxes
#print axioms FieldTarget.DiskMatrix.eventually_common_boxes
#print axioms FieldTarget.DiskMatrix.exists_boxes
