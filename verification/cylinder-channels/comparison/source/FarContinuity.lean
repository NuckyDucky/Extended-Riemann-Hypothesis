import SignedPrimePairDistance

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter Real
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical Topology

theorem cells_subset_right {U V W : ℝ} (hVW : V ≤ W) : cells U V ⊆ cells U W := by
  intro m hm
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  exact mem_Ico.mpr ⟨h₁,h₂.trans_le (Nat.ceil_mono (exp_le_exp.mpr hVW))⟩

theorem mass_zero_beyond {U V W : ℝ} (hU : 0 ≤ U) {m : ℕ}
    (hm : m ∈ cells U W) (hn : m ∉ cells U V) : mass U V m = 0 := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (clip_bounds hU hm).1
  have hceil : ⌈exp V⌉₊ ≤ m := le_of_not_gt fun ht =>
    hn (mem_Ico.mpr ⟨(mem_Ico.mp hm).1,ht⟩)
  have hl := (Real.le_log_iff_exp_le hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil))
  have hr := hl.trans (Real.log_le_log hp (Nat.cast_le.mpr (Nat.le_succ m)))
  unfold mass clippedLogEndpoint
  rw [min_eq_left hl, min_eq_left hr, sub_self]

/-- A fixed larger set of indices gives the exact same integral, including
at the point where a new cell begins. -/
theorem cells_extend_sum (b : ℕ → ℝ) {U V W : ℝ} (hU : 0 ≤ U) (hVW : V ≤ W) :
    (∑ m ∈ cells U V, mass U V m * b m) = ∑ m ∈ cells U W, mass U V m * b m := by
  refine sum_subset (cells_subset_right hVW) fun m hm hn => ?_
  rw [mass_zero_beyond hU hm hn, zero_mul]

theorem farIntegral_continuousAt (a : ℕ → ℝ) (H : ℕ) {U V : ℝ}
    (hU : 0 ≤ U) (hUV : U < V) : ContinuousAt (farIntegral a H U) V := by
  let W := V + (V - U)
  have hW : V < W := by dsimp [W]; linarith
  have hc : Continuous (fun v : ℝ => ∑ m ∈ cells U W, mass U v m * distant a H m) := by
    apply continuous_finsetSum
    intro m _
    unfold mass clippedLogEndpoint
    fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [eventually_lt_nhds hW] with v hv
  exact (cells_extend_sum (distant a H) hU hv.le).symm

theorem mass_mono_right {U V W : ℝ} (hU : 0 ≤ U) (hVW : V ≤ W)
    {m : ℕ} (hm : m ∈ cells U W) : mass U V m ≤ mass U W m := by
  by_cases hv : m ∈ cells U V
  · have hl := (clip_bounds hU hv).2.1
    have he : clippedLogEndpoint U V m = clippedLogEndpoint U W m := by
      unfold clippedLogEndpoint
      rw [min_eq_right hl, min_eq_right (hl.trans hVW)]
    unfold mass
    rw [he]
    exact sub_le_sub le_rfl (exp_le_exp.mpr (neg_le_neg
      (max_le_max le_rfl (min_le_min hVW le_rfl))))
  · rw [mass_zero_beyond hU hm hv]
    exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg
      (sub_nonneg.mp (clip_bounds hU hm).2.2.2)))

theorem weighted_square_mono (a : ℕ → ℝ) {U V W : ℝ}
    (hU : 0 ≤ U) (_hUV : U ≤ V) (hVW : V ≤ W) :
    (∑ m ∈ cells U V, mass U V m * (score a m)^2) ≤
      ∑ m ∈ cells U W, mass U W m * (score a m)^2 := by
  rw [cells_extend_sum (fun m => (score a m)^2) hU hVW]
  exact sum_le_sum fun _ hm => mul_le_mul_of_nonneg_right
    (mass_mono_right hU hVW hm) (sq_nonneg _)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.cells_subset_right
#print axioms FieldTarget.PrimePairs.mass_zero_beyond
#print axioms FieldTarget.PrimePairs.cells_extend_sum
#print axioms FieldTarget.PrimePairs.farIntegral_continuousAt
#print axioms FieldTarget.PrimePairs.mass_mono_right
#print axioms FieldTarget.PrimePairs.weighted_square_mono
