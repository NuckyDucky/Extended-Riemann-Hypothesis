import FixedDottieCheck

/-!
# A controlled test of a whole-grid check

The synthetic input is the exact coefficient vector of the constant one,
with the same constant as its inverse and outer bound. These records test
the rational arithmetic and imply no field-specific measurement claims.
-/

namespace FieldTarget.FixedDottieMesh.GridDemo

open DiskMatrix Finset

def unitRecord (m : ℕ) : DiskRecord m where
  d := 1
  b := fun _ => (1,0)
  A := fun i => if i.val = 0 then (1,0) else 0

theorem too_short :
    checkGrid 0 0 1 1 1 1 (fun _ => unitRecord 1) = false := by
  decide +kernel

private theorem row_unit (m i : ℕ) (hi : i < m) :
    row (column (unitRecord m).A) (column (unitRecord m).b) i =
      (if i = 0 then 1 else 0) := by
  rw [row, sum_eq_single_of_mem 0 (by simp)]
  · have hm : m ≠ 0 := by omega
    by_cases h : i = 0 <;> simp [column, unitRecord, value, hi, h, hm]
  · intro j _ hj
    have h : ¬ j < 1 := by omega
    simp [column, unitRecord, h]

private theorem cap_unit (m : ℕ) (R : ℝ) : cap (unitRecord m).b R = 1 := by
  change ∑ j : Fin 1, ‖value (1,0)‖ * R ^ j.val = 1
  simp [value]

private theorem score_unit (m : ℕ) (r R : ℝ) (hq : r / R = 62 / 63) :
    score (column (unitRecord m).A) (unitRecord m).b r R 1 m =
      126 * (62 / 63 : ℝ)^m := by
  have hres : residual (column (unitRecord m).A) (unitRecord m).b r m = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [row_unit m i (mem_range.mp hi), sub_self, norm_zero, zero_mul]
  rw [score, hres, zero_add, tail, cap_unit, hq]
  ring

set_option maxRecDepth 8192
/-- The two numerical costs leave a strict margin even when doubled. -/
theorem margin :
    2 * (126 * (62 / 63 : ℝ)^384 + 63 * (1 / 384 + 2 * (dyadicStep 384 : ℝ))) < 1 := by
  have hq : (62 / 63 : ℝ)^384 < 1 / 450 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (show (62 : ℕ)^384 * 450 < 63^384 by decide +kernel)
  have hd : (dyadicStep 384 : ℝ) < 1 / 4096 := by
    unfold dyadicStep
    push_cast
    rw [div_pow, one_pow, one_div_lt_one_div (by positivity) (by norm_num)]
    exact_mod_cast (show (4096 : ℕ) < 2^384 by decide +kernel)
  calc
    _ ≤ 2 * (126 * (1/450 : ℝ) + 63 * (1/384 + 2 * (1/4096))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hq.le (by norm_num))
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hd.le (by norm_num))) (by norm_num))) (by norm_num)
    _ < 1 := by norm_num

theorem unit_pass (a : Address) :
    checkAt a 1 384 384 (unitRecord 384).A (unitRecord 384).b = true := by
  let x := unitRecord 384
  have hr : 0 ≤ innerQ a := by unfold innerQ; positivity
  have hR : 0 < outerQ a := by unfold outerQ; positivity
  have hq : innerQ a / outerQ a = 62 / 63 := by
    unfold innerQ outerQ
    field_simp
    norm_num
  have hrR := (div_lt_one hR).mp (hq.trans_lt (by norm_num))
  have hq' : (innerQ a : ℝ) / outerQ a = 62 / 63 := by
    rw [← Rat.cast_div, hq]
    norm_num
  have hn := errorQ_noise_le a x.b (show (0 : ℚ) ≤ 1 by norm_num) 384 384 384
    (by exact_mod_cast hr) (by exact_mod_cast hR) hq'
  rw [cap_unit, one_mul] at hn
  have hbound := checkBound_le_twice x.A x.b (errorQ a 1 384 384 384)
    hr hrR zero_le_one (errorQ_nonneg a zero_le_one)
  rw [Rat.cast_one, score_unit _ _ _ hq'] at hbound
  refine (checkAt_iff _ _ _ _ _ _).mpr ⟨by decide +kernel, ?_⟩
  refine (passes_iff _ _ _ _ _ _).mpr
    ⟨hr, hrR, zero_le_one, errorQ_nonneg a zero_le_one, ?_⟩
  have h : (checkBound x.A x.b (errorQ a 1 384 384 384) (innerQ a) (outerQ a) 1 : ℝ) < 1 := by
    push_cast at hn
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hn)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_lt margin)
  exact_mod_cast h

/-- The passing test is uniform in both the number of levels and the height. -/
theorem unit_grid_pass (N H : ℕ) :
    checkGrid N H 384 384 384 1 (fun _ => unitRecord 384) = true :=
  (checkGrid_iff _ _ _ _ _ _ _).mpr (fun a => unit_pass a.val)

/- Execute the finite computation as a separate smoke test. -/
#eval checkGrid 0 0 384 384 384 1 (fun _ => unitRecord 384)

end FieldTarget.FixedDottieMesh.GridDemo

#print axioms FieldTarget.FixedDottieMesh.GridDemo.too_short
#print axioms FieldTarget.FixedDottieMesh.GridDemo.margin
#print axioms FieldTarget.FixedDottieMesh.GridDemo.unit_pass
#print axioms FieldTarget.FixedDottieMesh.GridDemo.unit_grid_pass
