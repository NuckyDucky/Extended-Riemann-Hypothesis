import Discriminant23Height100Exponentials
import Discriminant23ThetaScale320

namespace FieldTarget

open Complex

noncomputable section

set_option exponentiation.threshold 1024

def height100ExpValue (n : ℤ) : ℝ := (n : ℝ) / (height100ExpScale : ℝ)

theorem gaussianScaled_height100ExpValue (n : ℤ) :
    gaussianScaled ⟨n, 0⟩ height100ExpScale = (height100ExpValue n : ℂ) := by
  simp [gaussianScaled, height100ExpValue, GaussianInt.toComplex_def']

def height100PositiveExpOfNegative (n : ℤ) : ℤ :=
  (height100ExpScale : ℤ) * (height100ExpScale : ℤ) / n.natAbs

def height100PositiveExpNumerator (p : ℕ) (i : Fin 96) : ℤ :=
  height100PositiveExpOfNegative (height100Phase (-4) 0 p i).re

theorem height100_exp_le {p : ℕ} (hp : p < 64) (i : Fin 96) :
    Real.exp (height100Node p i) ≤ 160 := calc
  _ ≤ Real.exp 5 := Real.exp_le_exp.mpr (height100Node_mem hp i).2
  _ = Real.exp 1 ^ (5 : ℕ) := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  _ ≤ (11 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _
  _ ≤ _ := by norm_num

private theorem inverseExp_error {p : ℕ} (hp : p < 64) (i : Fin 96) :
    |Real.exp (-height100Node p i) - height100ExpValue (height100Phase (-4) 0 p i).re| ≤
      1 / 10 ^ 89 := by
  have h := (Complex.abs_re_le_norm _).trans
    (height100Phase_error (a := -4) (b := 0) (by norm_num) (by norm_num) (by norm_num) hp i)
  have hv : gaussExpMultiplier (-4) 0 = -1 := by norm_num [gaussExpMultiplier]
  simpa only [hv, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.sub_re,
    gaussianScaled_re_eq, Complex.ofReal_re, height100ExpValue] using h

private theorem reciprocal_rounding {n : ℤ} (hn : 0 < n) :
    |1 / height100ExpValue n - height100ExpValue (height100PositiveExpOfNegative n)| ≤
      2 / (height100ExpScale : ℝ) := by
  let a : GaussianInt := ⟨(height100ExpScale : ℤ) * (height100ExpScale : ℤ), 0⟩
  let d : ℕ := n.natAbs
  have hD : 0 < d := Int.natAbs_pos.mpr hn.ne'
  have hDint : (d : ℤ) = n := Int.natAbs_of_nonneg hn.le
  have hDcast : (d : ℝ) = (n : ℝ) := by rw [← Int.cast_natCast, hDint]
  have h := (Complex.abs_re_le_norm _).trans
    (norm_gaussianFloorDiv_error a (s := height100ExpScale) hD (by norm_num [height100ExpScale]))
  rw [Complex.sub_re, gaussianScaled_re_eq, gaussianScaled_re_eq, Nat.cast_mul] at h
  have hFirst : (a.re : ℝ) / ((height100ExpScale : ℝ) * (d : ℝ)) = 1 / height100ExpValue n := by
    unfold height100ExpValue
    dsimp only [a]
    rw [hDcast]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hS : (height100ExpScale : ℝ) ≠ 0 := by norm_num [height100ExpScale]
    field_simp
  rwa [hFirst] at h

theorem height100_positive_exp_error {p : ℕ} (hp : p < 64) (i : Fin 96) :
    |Real.exp (height100Node p i) - height100ExpValue (height100PositiveExpNumerator p i)| ≤
      1 / 10 ^ 84 := by
  let e := Real.exp (-height100Node p i)
  let n := (height100Phase (-4) 0 p i).re
  let r := height100ExpValue n
  have hErr : |e - r| ≤ (1 / 10 ^ 89 : ℝ) := inverseExp_error hp i
  have hE : (1 / 160 : ℝ) ≤ e := by
    dsimp only [e]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (height100_exp_le hp i)
  have hR : (1 / 161 : ℝ) ≤ r := by linarith only [(abs_le.mp hErr).2, hE]
  have hpE : 0 < e := lt_of_lt_of_le (by norm_num) hE
  have hpR : 0 < r := lt_of_lt_of_le (by norm_num) hR
  have hS : (0 : ℝ) < (height100ExpScale : ℝ) := by norm_num [height100ExpScale]
  have hn : 0 < n := by exact_mod_cast ((div_pos_iff_of_pos_right hS).mp hpR)
  have hRecip : Real.exp (height100Node p i) = 1 / e := by
    simp only [e, Real.exp_neg, one_div, inv_inv]
  have hExact : (Real.exp (height100Node p i) - 1 / r) * (e * r) = r - e := by
    rw [hRecip]
    field_simp [hpE.ne', hpR.ne']
  have hFraction : |Real.exp (height100Node p i) - 1 / r| ≤ (25760 / 10 ^ 89 : ℝ) := by
    have h := hErr
    rw [abs_sub_comm e r, ← hExact, abs_mul, abs_of_pos (mul_pos hpE hpR)] at h
    have hLower : (1 / 25760 : ℝ) ≤ e * r := by
      convert mul_le_mul hE hR (by norm_num) hpE.le using 1
      norm_num
    have h' := (mul_le_mul_of_nonneg_left hLower (abs_nonneg _)).trans h
    linarith only [h']
  have hRound : |1 / r - height100ExpValue (height100PositiveExpNumerator p i)| ≤
      2 / (height100ExpScale : ℝ) := reciprocal_rounding hn
  calc
    _ ≤ |Real.exp (height100Node p i) - 1 / r| +
        |1 / r - height100ExpValue (height100PositiveExpNumerator p i)| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (Real.exp (height100Node p i) - 1 / r)
          (1 / r - height100ExpValue (height100PositiveExpNumerator p i))
    _ ≤ _ := (add_le_add hFraction hRound).trans (by norm_num [height100ExpScale])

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

private def heatDenominator : ℕ := discriminant23ThetaScale320Denominator * height100ExpScale

def height100HeatOfPositiveExp (n : ℤ) : ℤ :=
  intFixedPointExp (-(discriminant23ThetaScale320Numerator : ℤ) * n) heatDenominator
    height100ExpScale 10 80

def height100HeatNumerator (p : ℕ) (i : Fin 96) : ℤ :=
  height100HeatOfPositiveExp (height100PositiveExpNumerator p i)

def height100Heat (p : ℕ) (i : Fin 96) : ℝ :=
  Real.exp (-discriminant23ThetaScale * Real.exp (height100Node p i))

theorem height100Heat_mem_unit (p : ℕ) (i : Fin 96) :
    0 ≤ height100Heat p i ∧ height100Heat p i ≤ 1 := by
  have hScale : 0 ≤ discriminant23ThetaScale :=
    (by unfold discriminant23ThetaScale320Approx; positivity : 0 ≤ discriminant23ThetaScale320Approx).trans
      discriminant23_thetaScale_dyadic_320.1
  exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hScale) (Real.exp_nonneg _))⟩

theorem height100_heat_error {p : ℕ} (hp : p < 64) (i : Fin 96) :
    |height100Heat p i - height100ExpValue (height100HeatNumerator p i)| ≤ 3 / 10 ^ 84 := by
  let E := Real.exp (height100Node p i)
  let e := height100PositiveExpNumerator p i
  let v := height100ExpValue e
  have hEV : |E - v| ≤ (1 / 10 ^ 84 : ℝ) := height100_positive_exp_error hp i
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (height100Node_mem hp i).1
  have hE' : E ≤ 160 := height100_exp_le hp i
  have hv : 0 ≤ v := by linarith only [(abs_le.mp hEV).2, hE]
  have hv' : v ≤ 161 := by linarith only [(abs_le.mp hEV).1, hE']
  have hA : 0 ≤ discriminant23ThetaScale320Approx := by unfold discriminant23ThetaScale320Approx; positivity
  have hA' : discriminant23ThetaScale320Approx ≤ 2 := by
    norm_num [discriminant23ThetaScale320Approx, discriminant23ThetaScale320Numerator,
      discriminant23ThetaScale320Denominator]
  have hExactA := hA.trans discriminant23_thetaScale_dyadic_320.1
  let z := -discriminant23ThetaScale320Approx * v
  have hz : z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hv
  have hz' : -322 ≤ z := by
    have h := mul_le_mul hA' hv' hv (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [z]
    linarith only [h]
  let a : GaussianInt := ⟨-(discriminant23ThetaScale320Numerator : ℤ) * e, 0⟩
  have hArg : gaussianScaled a heatDenominator = (z : ℂ) := by
    simp only [a, gaussianScaled, GaussianInt.toComplex_def', heatDenominator, z, v,
      discriminant23ThetaScale320Approx, height100ExpValue]
    push_cast
    ring
  have hSmall : ‖gaussianScaled a (heatDenominator * 2 ^ 10)‖ ≤ 1 / 2 := by
    have h : gaussianScaled a (heatDenominator * 2 ^ 10) =
        gaussianScaled a heatDenominator / (2 : ℂ) ^ 10 := by
      simp only [gaussianScaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]
    rw [h, hArg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz]
    norm_num
    linarith only [hz']
  have hNumerical := norm_exp_sub_gaussianFixedPointExp a (s := height100ExpScale)
    (by norm_num [heatDenominator, discriminant23ThetaScale320Denominator, height100ExpScale])
    (by norm_num [height100ExpScale]) 10 80
    (by rw [hArg, Complex.ofReal_re]; exact hz) hSmall (by norm_num [Nat.factorial, height100ExpScale])
  have ha : gaussianFixedPointExp a heatDenominator height100ExpScale 10 80 =
      ⟨height100HeatNumerator p i, 0⟩ := by
    unfold a
    rw [gaussianFixedPointExp_real_eq]
    rfl
  rw [hArg, ha, ← Complex.ofReal_exp] at hNumerical
  have hRound : |Real.exp z - height100ExpValue (height100HeatNumerator p i)| ≤ (1 / 10 ^ 88 : ℝ) := by
    have h := (Complex.abs_re_le_norm _).trans hNumerical
    rw [Complex.sub_re, Complex.ofReal_re, gaussianScaled_re_eq] at h
    exact h.trans (by norm_num [Nat.factorial, height100ExpScale])
  have hTheta : |(-discriminant23ThetaScale * E) - z| ≤
      (1 / (discriminant23ThetaScale320Denominator : ℝ) * 160 + 2 / 10 ^ 84) := by
    have h : (-discriminant23ThetaScale * E) - z =
        -((discriminant23ThetaScale - discriminant23ThetaScale320Approx) * E +
          discriminant23ThetaScale320Approx * (E - v)) := by
      dsimp only [z]
      ring
    rw [h, abs_neg]
    calc
      _ ≤ |(discriminant23ThetaScale - discriminant23ThetaScale320Approx) * E| +
          |discriminant23ThetaScale320Approx * (E - v)| := abs_add_le _ _
      _ = |discriminant23ThetaScale - discriminant23ThetaScale320Approx| * E +
          discriminant23ThetaScale320Approx * |E - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hA]
      _ ≤ _ := by
        have hs := add_le_add
          (mul_le_mul discriminant23_thetaScale320_error hE' (Real.exp_nonneg _) (by norm_num))
          (mul_le_mul hA' hEV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
        linarith only [hs]
  have hExp := (abs_exp_sub_exp_le_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hExactA) (Real.exp_nonneg _)) hz).trans hTheta
  unfold height100Heat
  change |Real.exp (-discriminant23ThetaScale * E) - _| ≤ _
  calc
    _ ≤ |Real.exp (-discriminant23ThetaScale * E) - Real.exp z| +
        |Real.exp z - height100ExpValue (height100HeatNumerator p i)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (Real.exp (-discriminant23ThetaScale * E) - Real.exp z)
        (Real.exp z - height100ExpValue (height100HeatNumerator p i))
    _ ≤ _ := (add_le_add hExp hRound).trans (by norm_num [discriminant23ThetaScale320Denominator])

#print axioms height100_positive_exp_error
#print axioms height100_heat_error

end
end FieldTarget
