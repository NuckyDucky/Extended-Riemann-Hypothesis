import GreenFieldCover

namespace GreenFieldSharp
open FieldTarget Real GreenFixedVerdict

theorem plan (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (sharp : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C ≥ 0, ∃ N : ℕ, ∀ m ≥ N,
      |centeredSplitPrimeCellScore M m| ≤ C * (m:ℝ)^(1/2+ε)) : Plan M := by
  by_contra hp
  obtain ⟨κ,hk,hk',h⟩ := (persistent_iff M).mpr hp
  obtain ⟨t,ht⟩ := h (κ/4) (by positivity)
  obtain ⟨C,hC,N,hN⟩ := sharp (κ/8) (by positivity) (by linarith)
  let u := max t (max (N:ℝ) (4*C/(κ/2)))
  have hu : t ≤ u := le_max_left _ _
  have hn : (N:ℝ) ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hu0 := (Nat.cast_nonneg N).trans hn
  have hc : 4*C/(κ/2) ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨i,hi⟩ := (ht u hu).one
  obtain ⟨hm,hbig⟩ := hi 0 (Nat.zero_le _)
  rw [Nat.add_zero] at hm hbig
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hm
  have hni : N ≤ i := (Nat.le_floor (hn.trans (by linarith [add_one_le_exp u]))).trans hl
  have hi' : (i:ℝ) < exp ((1+κ/4)*u) := Nat.lt_ceil.mp hr
  have he : 4*C ≤ exp (κ/2*u) := by
    have := (div_le_iff₀ (by positivity : 0 < κ/2)).mp hc
    linarith [add_one_le_exp (κ/2*u)]
  have hgap : κ/2 + (1+κ/4)*(1/2+κ/8) ≤ 1/2+κ := by
    nlinarith [mul_lt_mul_of_pos_left hk' hk]
  apply hbig.not_ge
  calc
    _ ≤ C * (i:ℝ)^(1/2+κ/8) := (le_abs_self _).trans (hN i hni)
    _ ≤ C * (exp ((1+κ/4)*u))^(1/2+κ/8) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hi'.le (by positivity)) hC
    _ ≤ exp ((1/2+κ)*u)/4 := by
      rw [← Real.exp_mul,le_div_iff₀ (by norm_num : (0:ℝ)<4)]
      rw [show C * exp ((1+κ/4)*u*(1/2+κ/8)) * 4 =
        4*C * exp ((1+κ/4)*u*(1/2+κ/8)) by ring]
      refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hgap hu0]

#print axioms plan
end GreenFieldSharp
