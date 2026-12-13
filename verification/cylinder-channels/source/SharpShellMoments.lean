import TertiaryCounts

/-! A one-sided consequence of a sharp Chebotarev remainder. All sufficiently
late windows work, with relative width one. The remainder is a hypothesis. -/
namespace FieldTarget.PrimePairs.SharpShell
open DyadicPrimeWindow Finset TertiaryWindow TertiaryBridge
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical
noncomputable section

def Upper (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    f m ≤ Real.exp ((1/2 + ε) * Real.log m)

theorem late_moment {f : ℕ → ℝ} (hf : Upper f) {κ : ℝ} (hk : 0 < κ) :
    ∃ T : ℝ, ∀ U : ℝ, T ≤ U → 0 ≤ U ∧
      moment U (2*U) (fun m => Real.exp (tilt (Real.exp (-(κ/2*U))) U (2*U) m * f m))
        ≤ (2*U-U)*Real.exp 1 := by
  obtain ⟨M,hM⟩ := hf (κ/4) (by positivity)
  refine ⟨M,fun U hu => ?_⟩
  have h0 : 0 ≤ U := (Nat.cast_nonneg M).trans hu
  have hv : U ≤ 2*U := by linarith
  refine ⟨h0,?_⟩
  have hbase : M ≤ ⌊Real.exp U⌋₊ :=
    Nat.le_floor (hu.trans (by linarith only [Real.add_one_le_exp U]))
  unfold moment
  rw [← total_width h0 hv, sum_mul]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨_,hl,he,hw⟩ := clip_bounds h0 hm
  refine mul_le_mul_of_nonneg_left (max_le (Real.one_le_exp (by norm_num)) ?_) hw
  apply Real.exp_le_exp.mpr
  have hb := hM m (hbase.trans (mem_Ico.mp hm).1)
  unfold tilt
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [he,mul_le_mul_of_nonneg_left hl hk.le]

theorem all_rates {f : ℕ → ℝ} (hf : Upper f) : SmallMoments f := by
  intro κ hk _
  obtain ⟨T,h⟩ := late_moment hf hk
  refine ⟨1,one_pos,fun t => ⟨max t T,le_max_left _ _,?_⟩⟩
  simpa only [one_add_one_eq_two] using h (max t T) (le_max_right _ _)

theorem upper_to_lift (tag : ℕ → Bool) (a : ℕ → ℝ) (h : Upper (score a)) :
    LiftBudget tag a :=
  (lift_iff_moment tag a).mpr (all_rates h)

end
end FieldTarget.PrimePairs.SharpShell

#print axioms FieldTarget.PrimePairs.SharpShell.late_moment
#print axioms FieldTarget.PrimePairs.SharpShell.all_rates
#print axioms FieldTarget.PrimePairs.SharpShell.upper_to_lift
