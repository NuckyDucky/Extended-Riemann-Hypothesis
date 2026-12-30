import GreenWordBudget

namespace GreenWordInterior
open GreenWordWeight

theorem margin (u : ℝ) : 2 * Real.exp u ≤ Real.exp (u+1) := by
  rw [Real.exp_add, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le

theorem inside {κ δ u : ℝ} (hk : κ < 1/2) (hd : 0 < δ) (hu : 0 ≤ u)
    (ht : (2+δ)/δ ≤ u) {k : ℕ}
    (hmem : k ∈ GreenWaveCell.s (u+1) ((1+δ/2)*(u+1))) :
    ⌊Real.exp u⌋₊ + ⌊Real.exp ((1/2+κ)*u)/100⌋₊ ≤ k ∧
      k < ⌈Real.exp ((1+δ)*u)⌉₊ := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hmem
  constructor
  · refine le_trans (Nat.le_floor ?_) hl
    rw [Nat.cast_add]
    have he : Real.exp ((1/2+κ)*u) ≤ Real.exp u :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk.le hu])
    exact (add_le_add (Nat.floor_le (Real.exp_pos _).le)
      (Nat.floor_le (by positivity : 0 ≤ Real.exp ((1/2+κ)*u)/100))).trans
        (by linarith only [he,margin u,Real.exp_pos u])
  · exact hr.trans_le (Nat.ceil_mono (Real.exp_le_exp.mpr
      (by linarith only [(div_le_iff₀ hd).mp ht])))

theorem root_lower {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u/2) ≤ root ⌊Real.exp (u+1)⌋₊ := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Real.exp_add, add_halves]
  linarith only [margin u, Real.one_le_exp hu, Nat.lt_floor_add_one (Real.exp (u+1))]

theorem fee {κ u : ℝ} (hu : 0 ≤ u) :
    GreenWordBudget.fee ⌊Real.exp ((1/2+κ)*u)/100⌋₊ (u+1) ≤ Real.exp (κ*u) / 2 := by
  have hr := root_lower hu
  rw [GreenWordBudget.fee, div_le_iff₀ ((Real.exp_pos _).trans_le hr)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ Real.exp (κ*u)/2))
  have hl : 9 * Real.log 4 ≤ 27 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul hl (Nat.floor_le (by positivity : 0 ≤ Real.exp ((1/2+κ)*u)/100))
    (Nat.cast_nonneg _) (by norm_num)).trans ?_
  rw [show (1/2+κ)*u = κ*u + u/2 by ring, Real.exp_add]
  linarith only [mul_pos (Real.exp_pos (κ*u)) (Real.exp_pos (u/2))]

#print axioms margin
#print axioms inside
#print axioms root_lower
#print axioms fee
end GreenWordInterior
