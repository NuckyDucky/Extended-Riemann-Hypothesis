import Discriminant23RefinedExponentials
import Discriminant23ThetaScaleFine

namespace FieldTarget

open Complex

noncomputable section

set_option exponentiation.threshold 1024

def refinedExpValue (n : ℤ) : ℝ := (n : ℝ) / (refinedExpScale : ℝ)

def refinedPositiveExpOfNegative (n : ℤ) : ℤ :=
  (refinedExpScale : ℤ) * (refinedExpScale : ℤ) / n.natAbs

def refinedPanelPositiveExpNumerator (p : ℕ) (i : Fin 24) : ℤ :=
  refinedPositiveExpOfNegative (refinedPhase (-4) 0 p i).re

private theorem refinedInverseExp_error {p : ℕ} (hp : p < 128) (i : Fin 24) :
    |Real.exp (-refinedPanelNode p i) - refinedExpValue (refinedPhase (-4) 0 p i).re| ≤ 1 / 10 ^ 70 := by
  have h := (Complex.abs_re_le_norm _).trans
    (refinedPhase_error (a := -4) (b := 0) (by norm_num) (by norm_num) (by norm_num) hp i)
  have hv : gaussExpMultiplier (-4) 0 = -1 := by norm_num [gaussExpMultiplier]
  simpa only [hv, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.sub_re,
    gaussianScaled_re_eq, Complex.ofReal_re, refinedExpValue] using h

theorem refinedPanelExp_le {p : ℕ} (hp : p < 128) (i : Fin 24) :
    Real.exp (refinedPanelNode p i) ≤ 160 := by
  have h : Real.exp (5 : ℝ) = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  calc
    _ ≤ Real.exp 5 := Real.exp_le_exp.mpr (refinedPanelNode_mem hp i).2
    _ = _ := h
    _ ≤ (11 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

private theorem refinedReciprocal_rounding {n : ℤ} (hn : 0 < n) :
    |1 / refinedExpValue n - refinedExpValue (refinedPositiveExpOfNegative n)| ≤
      2 / (refinedExpScale : ℝ) := by
  let a : GaussianInt := ⟨(refinedExpScale : ℤ) * (refinedExpScale : ℤ), 0⟩
  let d : ℕ := n.natAbs
  have hD : 0 < d := Int.natAbs_pos.mpr hn.ne'
  have hDint : (d : ℤ) = n := Int.natAbs_of_nonneg hn.le
  have hDcast : (d : ℝ) = (n : ℝ) := by rw [← Int.cast_natCast, hDint]
  have h := (Complex.abs_re_le_norm _).trans
    (norm_gaussianFloorDiv_error a (s := refinedExpScale) hD (by norm_num [refinedExpScale]))
  rw [Complex.sub_re, gaussianScaled_re_eq, gaussianScaled_re_eq, Nat.cast_mul] at h
  have hFirst : (a.re : ℝ) / ((refinedExpScale : ℝ) * (d : ℝ)) = 1 / refinedExpValue n := by
    unfold refinedExpValue
    dsimp only [a]
    rw [hDcast]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hS : (refinedExpScale : ℝ) ≠ 0 := by norm_num [refinedExpScale]
    field_simp
  rw [hFirst] at h
  exact h

theorem refinedPanelPositiveExp_error {p : ℕ} (hp : p < 128) (i : Fin 24) :
    |Real.exp (refinedPanelNode p i) - refinedExpValue (refinedPanelPositiveExpNumerator p i)| ≤
      1 / 10 ^ 65 := by
  let e := Real.exp (-refinedPanelNode p i)
  let n := (refinedPhase (-4) 0 p i).re
  let r := refinedExpValue n
  have hErr : |e - r| ≤ (1 / 10 ^ 70 : ℝ) := refinedInverseExp_error hp i
  have hE : (1 / 160 : ℝ) ≤ e := by
    dsimp only [e]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (refinedPanelExp_le hp i)
  have hR : (1 / 161 : ℝ) ≤ r := by linarith only [(abs_le.mp hErr).2, hE]
  have hpE : 0 < e := lt_of_lt_of_le (by norm_num) hE
  have hpR : 0 < r := lt_of_lt_of_le (by norm_num) hR
  have hS : (0 : ℝ) < (refinedExpScale : ℝ) := by norm_num [refinedExpScale]
  have hn : 0 < n := by exact_mod_cast ((div_pos_iff_of_pos_right hS).mp hpR)
  have hRecip : Real.exp (refinedPanelNode p i) = 1 / e := by
    simp only [e, Real.exp_neg, one_div, inv_inv]
  have hExact : (Real.exp (refinedPanelNode p i) - 1 / r) * (e * r) = r - e := by
    rw [hRecip]
    field_simp [hpE.ne', hpR.ne']
  have hFraction : |Real.exp (refinedPanelNode p i) - 1 / r| ≤ (25760 / 10 ^ 70 : ℝ) := by
    have h := hErr
    rw [abs_sub_comm e r, ← hExact, abs_mul, abs_of_pos (mul_pos hpE hpR)] at h
    have hLower : (1 / 25760 : ℝ) ≤ e * r := by
      convert mul_le_mul hE hR (by norm_num) hpE.le using 1
      norm_num
    have h' := (mul_le_mul_of_nonneg_left hLower (abs_nonneg _)).trans h
    linarith only [h']
  have hRound : |1 / r - refinedExpValue (refinedPanelPositiveExpNumerator p i)| ≤
      2 / (refinedExpScale : ℝ) := refinedReciprocal_rounding hn
  calc
    _ ≤ |Real.exp (refinedPanelNode p i) - 1 / r| +
        |1 / r - refinedExpValue (refinedPanelPositiveExpNumerator p i)| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (Real.exp (refinedPanelNode p i) - 1 / r)
          (1 / r - refinedExpValue (refinedPanelPositiveExpNumerator p i))
    _ ≤ _ := (add_le_add hFraction hRound).trans (by norm_num [refinedExpScale])

private theorem abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have ordered {a b : ℝ} (h : a ≤ b) (hb : b ≤ 0) : Real.exp b - Real.exp a ≤ b - a := by
    have hEq : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hDiff : 0 ≤ 1 - Real.exp (a - b) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))
    rw [hEq, ← mul_one_sub]
    calc
      _ ≤ 1 - Real.exp (a - b) := mul_le_of_le_one_left hDiff (Real.exp_le_one_iff.mpr hb)
      _ ≤ _ := by linarith only [Real.add_one_le_exp (a - b)]
  rcases le_total x y with h | h
  · rw [abs_sub_comm (Real.exp x) (Real.exp y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered h hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered h hx

private def refinedHeatDenominator : ℕ := refinedThetaScaleDenominator * refinedExpScale

def refinedHeatOfPositiveExp (e : ℤ) : ℤ :=
  intFixedPointExp (-(refinedThetaScaleNumerator : ℤ) * e) refinedHeatDenominator refinedExpScale 10 64

def refinedPanelHeatNumerator (p : ℕ) (i : Fin 24) : ℤ :=
  refinedHeatOfPositiveExp (refinedPanelPositiveExpNumerator p i)

def refinedPanelHeat (p : ℕ) (i : Fin 24) : ℝ :=
  Real.exp (-discriminant23ThetaScale * Real.exp (refinedPanelNode p i))

theorem refinedPanelHeat_error {p : ℕ} (hp : p < 128) (i : Fin 24) :
    |refinedPanelHeat p i - refinedExpValue (refinedPanelHeatNumerator p i)| ≤ 3 / 10 ^ 65 := by
  let E := Real.exp (refinedPanelNode p i)
  let e := refinedPanelPositiveExpNumerator p i
  let v := refinedExpValue e
  have hEV : |E - v| ≤ (1 / 10 ^ 65 : ℝ) := refinedPanelPositiveExp_error hp i
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (refinedPanelNode_mem hp i).1
  have hE' : E ≤ 160 := refinedPanelExp_le hp i
  have hv : 0 ≤ v := by linarith only [(abs_le.mp hEV).1, (abs_le.mp hEV).2, hE]
  have hv' : v ≤ 161 := by linarith only [(abs_le.mp hEV).1, hE']
  have hA : 0 ≤ refinedThetaScaleApprox := by unfold refinedThetaScaleApprox; positivity
  have hA' : refinedThetaScaleApprox ≤ 2 := by
    norm_num [refinedThetaScaleApprox, refinedThetaScaleNumerator, refinedThetaScaleDenominator]
  have hExactA := hA.trans discriminant23_thetaScale_dyadic_240.1
  let z := -refinedThetaScaleApprox * v
  have hz : z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hv
  have hz' : -322 ≤ z := by
    have h := mul_le_mul hA' hv' hv (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [z]
    linarith only [h]
  let a : GaussianInt := ⟨-(refinedThetaScaleNumerator : ℤ) * e, 0⟩
  have hArg : gaussianScaled a refinedHeatDenominator = (z : ℂ) := by
    simp only [a, gaussianScaled, GaussianInt.toComplex_def', refinedHeatDenominator, z, v,
      refinedThetaScaleApprox, refinedExpValue]
    push_cast
    ring
  have hSmall : ‖gaussianScaled a (refinedHeatDenominator * 2 ^ 10)‖ ≤ 1 / 2 := by
    have h : gaussianScaled a (refinedHeatDenominator * 2 ^ 10) =
        gaussianScaled a refinedHeatDenominator / (2 : ℂ) ^ 10 := by
      simp only [gaussianScaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]
    rw [h, hArg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz]
    norm_num
    linarith only [hz']
  have hNumerical := norm_exp_sub_gaussianFixedPointExp a (s := refinedExpScale)
    (by norm_num [refinedHeatDenominator, refinedThetaScaleDenominator, refinedExpScale])
    (by norm_num [refinedExpScale]) 10 64
    (by rw [hArg, Complex.ofReal_re]; exact hz) hSmall (by norm_num [Nat.factorial, refinedExpScale])
  have ha : gaussianFixedPointExp a refinedHeatDenominator refinedExpScale 10 64 =
      ⟨refinedPanelHeatNumerator p i, 0⟩ := by
    unfold a
    rw [gaussianFixedPointExp_real_eq]
    rfl
  rw [hArg, ha, ← Complex.ofReal_exp] at hNumerical
  have hRound : |Real.exp z - refinedExpValue (refinedPanelHeatNumerator p i)| ≤ (1 / 10 ^ 69 : ℝ) := by
    have h := (Complex.abs_re_le_norm _).trans hNumerical
    rw [Complex.sub_re, Complex.ofReal_re, gaussianScaled_re_eq] at h
    exact h.trans (by norm_num [Nat.factorial, refinedExpScale])
  have hTheta : |(-discriminant23ThetaScale * E) - z| ≤
      (1 / 2 ^ 240 * 160 + 2 / 10 ^ 65 : ℝ) := by
    have h : (-discriminant23ThetaScale * E) - z =
        -((discriminant23ThetaScale - refinedThetaScaleApprox) * E +
          refinedThetaScaleApprox * (E - v)) := by dsimp only [z]; ring
    rw [h, abs_neg]
    calc
      _ ≤ |(discriminant23ThetaScale - refinedThetaScaleApprox) * E| +
          |refinedThetaScaleApprox * (E - v)| := abs_add_le _ _
      _ = |discriminant23ThetaScale - refinedThetaScaleApprox| * E +
          refinedThetaScaleApprox * |E - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hA]
      _ ≤ _ := by
        have hs := add_le_add
          (mul_le_mul discriminant23_thetaScale_refined_error hE' (Real.exp_nonneg _) (by norm_num))
          (mul_le_mul hA' hEV (abs_nonneg _) (by norm_num))
        linarith only [hs]
  have hExp := (abs_exp_sub_exp_le_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hExactA) (Real.exp_nonneg _)) hz).trans hTheta
  change |Real.exp (-discriminant23ThetaScale * E) -
      refinedExpValue (refinedPanelHeatNumerator p i)| ≤ _
  calc
    _ ≤ |Real.exp (-discriminant23ThetaScale * E) - Real.exp z| +
        |Real.exp z - refinedExpValue (refinedPanelHeatNumerator p i)| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (Real.exp (-discriminant23ThetaScale * E) - Real.exp z)
          (Real.exp z - refinedExpValue (refinedPanelHeatNumerator p i))
    _ ≤ _ := (add_le_add hExp hRound).trans (by norm_num)

#print axioms refinedPanelExp_le
#print axioms refinedPanelPositiveExp_error
#print axioms refinedPanelHeat_error

end
end FieldTarget
