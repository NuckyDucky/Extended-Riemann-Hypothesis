import CylinderDworkWeights

/-! Exact finite Abel transport. A bound on one complete band alone cannot
be substituted for the uniform partial-prefix premise in recover_bound. -/
namespace FieldTarget.DworkCylinder
noncomputable section

def «prefix» (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

theorem prefix_succ (f : ℕ → ℝ) (n : ℕ) :
    «prefix» f (n+1) = «prefix» f n + f n := by
  simp [«prefix», Finset.sum_range_succ]

theorem abel (f g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i * g i) =
      «prefix» f n * g n +
        ∑ i ∈ Finset.range n, «prefix» f (i+1) * (g i - g (i+1)) := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ, prefix_succ f n]
    ring

theorem telescope (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (g (i+1) - g i)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem abel_increasing_bound (f g : ℕ → ℝ) (n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ i, 0 ≤ g i)
    (hmono : ∀ i, i < n → g i ≤ g (i+1))
    (hpre : ∀ j, j ≤ n → |«prefix» f j| ≤ C) :
    |∑ i ∈ Finset.range n, f i * g i| ≤ 2*C*g n := by
  rw [abel]
  refine (abs_add_le _ _).trans ?_
  have hfirst : |«prefix» f n * g n| ≤ C*g n := by
    rw [abs_mul, abs_of_nonneg (hg n)]
    exact mul_le_mul_of_nonneg_right (hpre n le_rfl) (hg n)
  have hrest :
      |∑ i ∈ Finset.range n, «prefix» f (i+1) * (g i - g (i+1))| ≤
        C*(g n - g 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← telescope g n, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h := hmono i hi'
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right (hpre (i+1) (by omega)) (sub_nonneg.mpr h)
  have hzero := mul_nonneg hC (hg 0)
  linarith only [hfirst,hrest,hzero]

/-- Start the finite sample at a≥2. Missing primes have coefficient zero.
All prefixes, including the endpoint, must obey the same bound. -/
theorem recover_bound (f : ℕ → ℝ) (a n : ℕ) (ha : 2 ≤ a) {C : ℝ}
    (hC : 0 ≤ C)
    (hpre : ∀ j, j ≤ n →
      |«prefix» (fun i => f i * dwork ((a+i : ℕ) : ℝ)) j| ≤ C) :
    |«prefix» f n| ≤ 4*C*((a+n : ℕ) : ℝ) := by
  let g : ℕ → ℝ := fun i => undo ((a+i : ℕ) : ℝ)
  let w : ℕ → ℝ := fun i => f i * dwork ((a+i : ℕ) : ℝ)
  have hp (i : ℕ) : (2:ℝ) ≤ ((a+i : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ a+i by omega)
  have hsum : (∑ i ∈ Finset.range n, w i * g i) = «prefix» f n := by
    unfold «prefix»
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w,g]
    rw [mul_assoc, dwork_undo (hp i), mul_one]
  have hb := abel_increasing_bound w g n hC
    (fun i => (undo_pos (hp i)).le)
    (fun i _ => undo_mono (hp i) (by exact_mod_cast (show a+i ≤ a+(i+1) by omega)))
    hpre
  rw [hsum] at hb
  refine hb.trans ?_
  have hc : 0 ≤ 2*C := by positivity
  have ht := mul_le_mul_of_nonneg_left (undo_le (hp n)) hc
  dsimp [g]
  linarith only [ht]

/-- Positive-area transfer on the same finite collection of cells.
The cell masses are allowed to be the original clipped log-cell weights. -/
theorem positive_area_of_prefix {ι : Type*} (S : Finset ι)
    (f : ι → ℕ → ℝ) (a n : ι → ℕ) (C mass : ι → ℝ)
    (ha : ∀ i ∈ S, 2 ≤ a i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hm : ∀ i ∈ S, 0 ≤ mass i)
    (hpre : ∀ i ∈ S, ∀ j, j ≤ n i →
      |«prefix» (fun t => f i t * dwork ((a i+t : ℕ) : ℝ)) j| ≤ C i) :
    (∑ i ∈ S, mass i * max («prefix» (f i) (n i)) 0) ≤
      ∑ i ∈ S, mass i * (4*C i*((a i+n i : ℕ) : ℝ)) := by
  apply Finset.sum_le_sum
  intro i hi
  refine mul_le_mul_of_nonneg_left ?_ (hm i hi)
  apply max_le
  · exact (le_abs_self _).trans (recover_bound (f i) (a i) (n i) (ha i hi)
      (hC i hi) (hpre i hi))
  · exact mul_nonneg (mul_nonneg (by norm_num) (hC i hi)) (Nat.cast_nonneg _)

end
end FieldTarget.DworkCylinder

#print axioms FieldTarget.DworkCylinder.prefix_succ
#print axioms FieldTarget.DworkCylinder.abel
#print axioms FieldTarget.DworkCylinder.telescope
#print axioms FieldTarget.DworkCylinder.abel_increasing_bound
#print axioms FieldTarget.DworkCylinder.recover_bound
#print axioms FieldTarget.DworkCylinder.positive_area_of_prefix
