import Discriminant23ThetaEnvelope
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

namespace FieldTarget

open Finset

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

private theorem arctan_series_tail {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    |Real.arctan x - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ↑(2 * k + 1)| ≤
      x ^ (2 * n + 1) / (1 - x ^ 2) := by
  let f (k : ℕ) : ℝ := (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ↑(2 * k + 1)
  let g (k : ℕ) : ℝ := x ^ (2 * n + 1) * (x ^ 2) ^ k
  have hX : x ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hx' hx (by decide : (2 : ℕ) ≠ 0)
  have hGeom := summable_geometric_of_lt_one (by positivity : 0 ≤ x ^ 2) hX
  have hG : Summable g := hGeom.mul_left _
  have hPoint (k : ℕ) : ‖f (k + n)‖ ≤ g k := by
    have hDen : (1 : ℝ) ≤ ((2 * (k + n) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + n) + 1)
    have hPow : x ^ (2 * (k + n) + 1) = g k := by
      dsimp only [g]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      _ = x ^ (2 * (k + n) + 1) / ↑(2 * (k + n) + 1) := by
        have hNonneg : 0 ≤ (2 : ℝ) * ((k : ℝ) + (n : ℝ)) + 1 := by positivity
        simp [f, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hNonneg]
      _ ≤ _ := (div_le_self (by positivity) hDen).trans_eq hPow
  have hAbs : Summable (fun k : ℕ ↦ ‖f (k + n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hPoint hG
  have hF : HasSum f (Real.arctan x) :=
    Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx')
  have hSplit : (∑ k ∈ Finset.range n, f k) + (∑' k : ℕ, f (k + n)) = Real.arctan x :=
    (hF.summable.sum_add_tsum_nat_add n).trans hF.tsum_eq
  change |Real.arctan x - ∑ k ∈ Finset.range n, f k| ≤ _
  rw [← hSplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k : ℕ, ‖f (k + n)‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' k, g k := hAbs.tsum_le_tsum hPoint hG
    _ = _ := by simp [g, tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ x ^ 2) hX, div_eq_mul_inv]

private def reciprocalArctanPrefix (q n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k * (1 / (q : ℚ)) ^ (2 * k + 1) / ↑(2 * k + 1)

private theorem reciprocalArctanPrefix_error {q : ℕ} (hq : 1 < q) (n : ℕ) :
    |Real.arctan (1 / (q : ℝ)) - (reciprocalArctanPrefix q n : ℝ)| ≤
      (1 / (q : ℝ)) ^ (2 * n + 1) / (1 - (1 / (q : ℝ)) ^ 2) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h := arctan_series_tail (x := 1 / (q : ℝ)) (by positivity)
    ((div_lt_one (by positivity)).mpr hq') n
  simpa only [reciprocalArctanPrefix, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using h

def machinPiPrefix (n m : ℕ) : ℚ :=
  16 * reciprocalArctanPrefix 5 n - 4 * reciprocalArctanPrefix 239 m

theorem abs_pi_sub_machinPiPrefix_le (n m : ℕ) :
    |Real.pi - (machinPiPrefix n m : ℝ)| ≤
      16 * ((1 / 5 : ℝ) ^ (2 * n + 1) / (1 - (1 / 5 : ℝ) ^ 2)) +
        4 * ((1 / 239 : ℝ) ^ (2 * m + 1) / (1 - (1 / 239 : ℝ) ^ 2)) := by
  have hFive := reciprocalArctanPrefix_error (q := 5) (by decide) n
  have hRest := reciprocalArctanPrefix_error (q := 239) (by decide) m
  have hMachin : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [machinPiPrefix, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hMachin, (abs_le.mp hFive).1, (abs_le.mp hRest).2]
  · linarith only [hMachin, (abs_le.mp hFive).2, (abs_le.mp hRest).1]

private theorem pi_interval_eighty :
    (314159265358979323846264338327950288419716939937510582097494459230781640628620899 : ℝ) / 10 ^ 80 ≤ Real.pi ∧
      Real.pi ≤ (314159265358979323846264338327950288419716939937510582097494459230781640628620900 : ℝ) / 10 ^ 80 := by
  have hFive := (reciprocalArctanPrefix_error (q := 5) (by decide) 60).trans
    (by norm_num : (1 / 5 : ℝ) ^ (2 * 60 + 1 : ℕ) / (1 - (1 / 5 : ℝ) ^ 2) ≤ 1 / 10 ^ 84)
  have hRest := (reciprocalArctanPrefix_error (q := 239) (by decide) 18).trans
    (by norm_num : (1 / 239 : ℝ) ^ (2 * 18 + 1 : ℕ) / (1 - (1 / 239 : ℝ) ^ 2) ≤ 1 / 10 ^ 84)
  have hMachin : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hLowerRat : (314159265358979323846264338327950288419716939937510582097494459230781640628620899 : ℚ) / 10 ^ 80 ≤
      16 * reciprocalArctanPrefix 5 60 - 4 * reciprocalArctanPrefix 239 18 - 2 / 10 ^ 83 := by
    decide +kernel
  have hUpperRat : 16 * reciprocalArctanPrefix 5 60 - 4 * reciprocalArctanPrefix 239 18 + 2 / 10 ^ 83 ≤
      (314159265358979323846264338327950288419716939937510582097494459230781640628620900 : ℚ) / 10 ^ 80 := by
    decide +kernel
  have hLower : (314159265358979323846264338327950288419716939937510582097494459230781640628620899 : ℝ) / 10 ^ 80 ≤
      16 * (reciprocalArctanPrefix 5 60 : ℝ) - 4 * (reciprocalArctanPrefix 239 18 : ℝ) - 2 / 10 ^ 83 := by
    have h : (((314159265358979323846264338327950288419716939937510582097494459230781640628620899 : ℚ) / 10 ^ 80 : ℚ) : ℝ) ≤
        ((16 * reciprocalArctanPrefix 5 60 - 4 * reciprocalArctanPrefix 239 18 - 2 / 10 ^ 83 : ℚ) : ℝ) :=
      Rat.cast_mono hLowerRat
    push_cast at h
    exact h
  have hUpper : 16 * (reciprocalArctanPrefix 5 60 : ℝ) - 4 * (reciprocalArctanPrefix 239 18 : ℝ) + 2 / 10 ^ 83 ≤
      (314159265358979323846264338327950288419716939937510582097494459230781640628620900 : ℝ) / 10 ^ 80 := by
    have h : ((16 * reciprocalArctanPrefix 5 60 - 4 * reciprocalArctanPrefix 239 18 + 2 / 10 ^ 83 : ℚ) : ℝ) ≤
        (((314159265358979323846264338327950288419716939937510582097494459230781640628620900 : ℚ) / 10 ^ 80 : ℚ) : ℝ) := Rat.cast_mono hUpperRat
    push_cast at h
    exact h
  constructor
  · linarith only [hMachin, hLower, (abs_le.mp hFive).1, (abs_le.mp hRest).2]
  · linarith only [hMachin, hUpper, (abs_le.mp hFive).2, (abs_le.mp hRest).1]

def refinedThetaScaleNumerator : ℕ :=
  2314807653997948393322171926380108003719830165328511239124046133728450492

def refinedThetaScaleDenominator : ℕ := 2 ^ 240

noncomputable def refinedThetaScaleApprox : ℝ :=
  (refinedThetaScaleNumerator : ℝ) / (refinedThetaScaleDenominator : ℝ)

theorem discriminant23_thetaScale_dyadic_240 :
    refinedThetaScaleApprox ≤ discriminant23ThetaScale ∧
      discriminant23ThetaScale ≤ refinedThetaScaleApprox + 1 / 2 ^ 240 := by
  have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)
  have hNN := Real.sqrt_nonneg 23
  have hPos : 0 < Real.sqrt (23 : ℝ) := by positivity
  have hLo : (479583152331271954159743806416269391999670704190412934648530911444825723590746408 : ℝ) / 10 ^ 80 ≤ Real.sqrt 23 := by
    nlinarith only [hSq, hNN]
  have hHi : Real.sqrt 23 ≤ (479583152331271954159743806416269391999670704190412934648530911444825723590746409 : ℝ) / 10 ^ 80 := by
    nlinarith only [hSq, hNN]
  unfold discriminant23ThetaScale
  constructor
  · apply (le_div_iff₀ hPos).mpr
    calc
      _ ≤ refinedThetaScaleApprox * ((479583152331271954159743806416269391999670704190412934648530911444825723590746409 : ℝ) / 10 ^ 80) :=
        mul_le_mul_of_nonneg_left hHi (by unfold refinedThetaScaleApprox; positivity)
      _ ≤ 2 * ((314159265358979323846264338327950288419716939937510582097494459230781640628620899 : ℝ) / 10 ^ 80) := by
        norm_num [refinedThetaScaleApprox, refinedThetaScaleNumerator, refinedThetaScaleDenominator]
      _ ≤ _ := mul_le_mul_of_nonneg_left pi_interval_eighty.1 (by norm_num)
  · apply (div_le_iff₀ hPos).mpr
    calc
      _ ≤ 2 * ((314159265358979323846264338327950288419716939937510582097494459230781640628620900 : ℝ) / 10 ^ 80) :=
        mul_le_mul_of_nonneg_left pi_interval_eighty.2 (by norm_num)
      _ ≤ (refinedThetaScaleApprox + 1 / 2 ^ 240) * ((479583152331271954159743806416269391999670704190412934648530911444825723590746408 : ℝ) / 10 ^ 80) := by
        norm_num [refinedThetaScaleApprox, refinedThetaScaleNumerator, refinedThetaScaleDenominator]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo (by unfold refinedThetaScaleApprox; positivity)

theorem discriminant23_thetaScale_refined_error :
    |discriminant23ThetaScale - refinedThetaScaleApprox| ≤ 1 / 2 ^ 240 := by
  rw [abs_of_nonneg (sub_nonneg.mpr discriminant23_thetaScale_dyadic_240.1)]
  linarith only [discriminant23_thetaScale_dyadic_240.2]

#print axioms discriminant23_thetaScale_dyadic_240
#print axioms discriminant23_thetaScale_refined_error

end FieldTarget
