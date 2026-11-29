import RationalFoldedMellinTaylor

namespace FieldTarget

open Finset MeasureTheory
open scoped Interval

noncomputable section

private theorem shifted_power_integral (c h : ℝ) (k : ℕ) :
    (∫ x in c - h..c + h, ((x - c : ℝ) : ℂ) ^ k) =
      (h : ℂ) * (h : ℂ) ^ k * (panelMoment k : ℂ) := by
  have hs := intervalIntegral.integral_comp_sub_right
    (a := c - h) (b := c + h) (f := fun x : ℝ ↦ (x : ℂ) ^ k) c
  rw [show c - h - c = -h by ring, show c + h - c = h by ring] at hs
  rw [hs]
  simp_rw [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, integral_pow]
  unfold panelMoment
  push_cast
  rw [← neg_one_mul (h : ℂ), mul_pow, pow_succ (h : ℂ)]
  ring

private theorem shifted_power_rule {m k : ℕ} (nodes weights : Fin m → ℚ) (c h : ℝ)
    (hMoment : (panelMoment k : ℝ) =
      ∑ i, (weights i : ℝ) * (nodes i : ℝ) ^ k) :
    rationalPanelRule nodes weights (fun x ↦ ((x - c : ℝ) : ℂ) ^ k) c h =
      (∫ x in c - h..c + h, ((x - c : ℝ) : ℂ) ^ k) := by
  have hMoment' := congrArg Complex.ofReal hMoment
  push_cast at hMoment'
  rw [shifted_power_integral, hMoment']
  unfold rationalPanelRule
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  beta_reduce
  rw [add_sub_cancel_left, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_pow]
  ring

theorem rationalPanelRule_power_exact {m : ℕ} (nodes weights : Fin m → ℚ)
    (c h : ℝ) (k : ℕ)
    (hMoment : ∀ j ≤ k, (panelMoment j : ℝ) = ∑ i, (weights i : ℝ) * (nodes i : ℝ) ^ j) :
    rationalPanelRule nodes weights (fun x ↦ (x : ℂ) ^ k) c h =
      ∫ x in c - h..c + h, (x : ℂ) ^ k := by
  let a (j : ℕ) := (c : ℂ) ^ (k - j) * (k.choose j : ℂ)
  have hExpand (x : ℝ) : (x : ℂ) ^ k =
      ∑ j ∈ range (k + 1), a j * ((x - c : ℝ) : ℂ) ^ j := by
    have h : (x : ℂ) = ((x - c : ℝ) : ℂ) + (c : ℂ) := by simp
    conv_lhs => rw [h, add_pow]
    apply sum_congr rfl
    intro j _
    unfold a
    ring
  have hEval (j : ℕ) (hj : j ∈ range (k + 1)) :
      rationalPanelRule nodes weights (fun x ↦ ((x - c : ℝ) : ℂ) ^ j) c h =
        ∫ x in c - h..c + h, ((x - c : ℝ) : ℂ) ^ j :=
    shifted_power_rule nodes weights c h (hMoment j (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp_rw [hExpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    unfold rationalPanelRule
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← hEval j hj]
    unfold rationalPanelRule
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · intro j _
    exact (show Continuous (fun x : ℝ ↦ a j * ((x - c : ℝ) : ℂ) ^ j) by
      fun_prop).intervalIntegrable _ _

theorem rationalCompositeRule_power_exact {m : ℕ} (nodes weights : Fin m → ℚ)
    (a h : ℝ) (P k : ℕ)
    (hMoment : ∀ j ≤ k, (panelMoment j : ℝ) = ∑ i, (weights i : ℝ) * (nodes i : ℝ) ^ j) :
    rationalCompositeRule nodes weights (fun x ↦ (x : ℂ) ^ k) a h P =
      ∫ x in a..a + 2 * (P : ℝ) * h, (x : ℂ) ^ k := by
  let b (j : ℕ) := a + 2 * (j : ℝ) * h
  let c (j : ℕ) := a + (2 * (j : ℝ) + 1) * h
  have hleft (j : ℕ) : b j = c j - h := by dsimp [b, c]; ring
  have hright (j : ℕ) : b (j + 1) = c j + h := by dsimp [b, c]; push_cast; ring
  have hstart : b 0 = a := by simp [b]
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ k) := by fun_prop
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := b) (n := P)
    (f := fun x : ℝ ↦ (x : ℂ) ^ k) (fun j _ ↦ hcont.intervalIntegrable (b j) (b (j + 1)))
  rw [hstart] at hsplit
  change (∑ j ∈ range P, ∫ x in b j..b (j + 1), (x : ℂ) ^ k) = _ at hsplit
  rw [rationalCompositeRule, ← hsplit]
  apply sum_congr rfl
  intro j _
  rw [hleft, hright]
  exact rationalPanelRule_power_exact nodes weights (c j) h k hMoment

theorem rationalFolded_weighted_moment_eq {m P k : ℕ} (hP : 0 < P)
    (nodes weights : Fin m → ℚ) (L : ℝ)
    (hMoment : ∀ j ≤ k, (panelMoment j : ℝ) = ∑ i, (weights i : ℝ) * (nodes i : ℝ) ^ j) :
    (∑ p ∈ rationalFoldedNodeIndices m P, (weights p.2 : ℝ) * (L / (4 * (P : ℝ))) *
      (rationalFoldedNode nodes L P p ^ k / (k.factorial : ℝ))) =
      L ^ (k + 1) / (2 * ((k + 1).factorial : ℝ)) := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hSpan : (0 : ℝ) + 2 * (P : ℝ) * (L / (2 * (P : ℝ))) = L := by
    rw [zero_add]
    field_simp
  have h := rationalCompositeRule_power_exact nodes weights 0 (L / (2 * (P : ℝ))) P k hMoment
  rw [hSpan] at h
  have hReal : (∑ p ∈ rationalFoldedNodeIndices m P, (weights p.2 : ℝ) *
      (L / (2 * (P : ℝ))) * rationalFoldedNode nodes L P p ^ k) =
      L ^ (k + 1) / ((k : ℝ) + 1) := by
    have hReal := congrArg Complex.re h
    simp only [rationalCompositeRule, rationalPanelRule, ← Complex.ofReal_ratCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Complex.ofReal_re, zero_add] at hReal
    rw [rationalFoldedNodeIndices, Finset.sum_product]
    convert hReal using 1
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [rationalFoldedNode]
    dsimp
    ring
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  calc
    _ = (∑ p ∈ rationalFoldedNodeIndices m P, (weights p.2 : ℝ) *
        (L / (2 * (P : ℝ))) * rationalFoldedNode nodes L P p ^ k) / (2 * (k.factorial : ℝ)) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [hReal, Nat.factorial_succ]
      push_cast
      have hK : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp

#print axioms rationalCompositeRule_power_exact
#print axioms rationalFolded_weighted_moment_eq

end
end FieldTarget
