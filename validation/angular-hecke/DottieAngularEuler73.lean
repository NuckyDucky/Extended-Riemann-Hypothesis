import DottieAngularOrbit
import Mathlib.Analysis.Real.Pi.Bounds

/-! The conjugate angular character and the actual split local polynomial
at 73 for the project's original quadratic twist. The two finite signs are
+ at (8 + 3i) and - at its conjugate, as in SuperZeta.MarkedBranch.original73
in the ordered frame (3 + 8i), (8 + 3i). -/

namespace GaussianAngular73.DottieOrbit

open Complex Set
open scoped ComplexConjugate
open SuperZeta SuperZeta.StirlingCorrection

noncomputable section

private theorem prime_of_norm73 {z : GaussianInt} (hz : z.norm.natAbs = 73) : Prime z := by
  apply Irreducible.prime
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have he := Zsqrtd.norm_eq_one_iff.mpr h
    omega
  · have hp : a.norm.natAbs * b.norm.natAbs = 73 := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hz]
    have hd : a.norm.natAbs ∣ 73 := ⟨b.norm.natAbs, hp.symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 73)).mp hd with h | h
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
    · rw [h] at hp
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by omega))

theorem gaussian_primes_over_73 :
    Prime generator ∧ Prime (star generator) ∧ generator * star generator = (73 : GaussianInt) :=
  ⟨prime_of_norm73 (by decide), prime_of_norm73 (by decide), by decide⟩

theorem conjugate_power_read (n : ℕ) :
    angularFour (GaussianInt.toComplex ((star generator) ^ n)) =
      conj ((primeMark ^ n : Circle) : ℂ) := by
  rw [← prime_power_read]
  have h : GaussianInt.toComplex ((star generator) ^ n) =
      conj (GaussianInt.toComplex (generator ^ n)) := by
    simp only [map_pow, GaussianInt.toComplex_star]
  rw [h]
  have ha (x : ℂ) : angularFour (conj x) = conj (angularFour x) := by
    simp only [angularFour, norm_conj, map_pow, map_div₀, conj_ofReal]
  exact ha _

/-- Conjugating the actual prime exchanges the upper angular reading with
the lower reading of the original pair. In upper-branch coordinates the
same operation is reflection across pi/4. -/
theorem conjugate_reflects_centerline (n : ℕ) (hn : 0 < n) :
    let u := primePhase n
    let z := GaussianInt.toComplex ((star generator) ^ n)
    angularFour z = angularFour (Dottie.phasePair u).2 ∧
      angularFour z = angularFour (Dottie.phasePair (Real.pi / 2-u)).1 := by
  obtain ⟨_, hphase⟩ := primePhase_spec n hn
  change angularFour _ = _ ∧ angularFour _ = _
  rw [conjugate_power_read, ← Circle.coe_inv_eq_conj, ← hphase]
  rw [(native_pair _).2, (native_pair _).1, Circle.exp_neg]
  refine ⟨rfl, ?_⟩
  rw [show 4 * (Real.pi/2-primePhase n) = 2*Real.pi - 4*primePhase n by ring,
    Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- The two conjugate places already lie on opposite sides of the fold at
the first power, independently of an approximation to the Dottie number. -/
theorem places73_straddle_fold {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi/2))
    (he : d = Real.cos d) :
    primePhase 1 < d ∧ d < Real.pi/2-primePhase 1 := by
  have hmark : (primeMark : ℂ) = (721 + 5280 * I) / 5329 := fourth_value
  have hr : 0 < (primeMark : ℂ).re := by
    rw [hmark]
    norm_num [Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hi : 0 ≤ (primeMark : ℂ).im := by
    rw [hmark]
    norm_num [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have h₀ := Complex.arg_nonneg_iff.mpr hi
  have hθ := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have hread : primePhase 1 = (primeMark : ℂ).arg/4 := by
    simp [primePhase, Circle.angleDiff, h₀]
  have hu : primePhase 1 < Real.pi / 8 := by rw [hread]; linarith
  have hd₁ : d ≤ 1 := he.trans_le (Real.cos_le_one d)
  constructor
  · by_contra! h
    have hd₃ : d < Real.pi / 3 := by linarith [Real.pi_pos]
    have hc := Real.strictAntiOn_cos (a := d) (b := Real.pi/3)
      ⟨hd.1.le, by linarith [hd.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hd₃
    rw [Real.cos_pi_div_three] at hc
    linarith [Real.pi_lt_four]
  · linarith [Real.pi_gt_three]

/-- The variable v is the local norm variable. The original twist has
opposite signs at its two conjugate Gaussian places above 73. -/
def originalDen73 (v : ℂ) : ℂ := (1 - (primeMark : ℂ) * v) *
  (1 + conj (primeMark : ℂ) * v)

/-- The six coefficients in SuperZeta.FieldWeights.branch, specialized mod 73.
The sign is the number of distinct roots of the branch quadratic minus one. -/
def quarticSign73 (r : ZMod 73) : ℤ :=
  ((Finset.univ.filter (fun x : ZMod 73 =>
    (310+930*r)*(x*x) + (-579-366*r)*x + (277-1318*r) = 0)).card : ℤ) - 1

theorem quartic_signs_at_both_places :
    ((46 : ZMod 73)^2 = -1 ∧ 8+3*(46 : ZMod 73) = 0 ∧ quarticSign73 46 = 1) ∧
    ((27 : ZMod 73)^2 = -1 ∧ 8-3*(27 : ZMod 73) = 0 ∧ quarticSign73 27 = -1) := by
  decide

theorem originalDen73_from_quartic (v : ℂ) :
    originalDen73 v =
      (1 - (quarticSign73 46 : ℂ) * angularFour (GaussianInt.toComplex generator) * v) *
      (1 - (quarticSign73 27 : ℂ) * angularFour (GaussianInt.toComplex (star generator)) * v) := by
  have hc : angularFour (GaussianInt.toComplex (star generator)) = conj (primeMark : ℂ) := by
    simpa only [pow_one] using conjugate_power_read 1
  rw [quartic_signs_at_both_places.1.2.2, quartic_signs_at_both_places.2.2.2, hc]
  change (1 - (primeMark : ℂ)*v) * (1 + conj (primeMark : ℂ)*v) = _
  change _ = (1 - ((1 : ℤ) : ℂ)*(primeMark : ℂ)*v) * (1 - ((-1 : ℤ) : ℂ)*conj (primeMark : ℂ)*v)
  norm_num

private theorem unit_product : (primeMark : ℂ) * conj (primeMark : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private theorem originalDen73_expand (v : ℂ) :
    originalDen73 v = 1 - (((primeMark : ℂ) - conj (primeMark : ℂ)) * v + v ^ 2) := by
  unfold originalDen73
  linear_combination -(v ^ 2) * unit_product

theorem originalDen73_exact (v : ℂ) :
    originalDen73 v = 1 - ((10560 : ℂ) / 5329 * I) * v - v^2 := by
  rw [originalDen73_expand]
  change 1 - ((angularFour _ - conj (angularFour _)) * v + v^2) = _
  rw [fourth_value]
  simp only [map_div₀, map_add, map_mul, map_ofNat, conj_I]
  ring

private theorem norm73_lt_eighth {w : ℂ} (hw : 1/2 ≤ w.re) :
    ‖((73 : ℝ) : ℂ) ^ (-w)‖ < 1/8 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  calc
    (73 : ℝ) ^ (-w.re) ≤ 73 ^ (-(1/2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (Real.sqrt 73)⁻¹ := by rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    _ < 1/8 := by
      have hs : (8 : ℝ) < Real.sqrt 73 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73), Real.sqrt_nonneg 73]
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hs

/-- A strictly positive signed margin for the actual two-place Euler
denominator throughout the closed right half of the critical strip and beyond. -/
theorem originalDen73_margin {w : ℂ} (hw : 1/2 ≤ w.re) :
    47/64 < (originalDen73 ((73 : ℂ) ^ (-w))).re := by
  let v := (73 : ℂ) ^ (-w)
  have hv : ‖v‖ < 1/8 := norm73_lt_eighth hw
  have hc : ‖(primeMark : ℂ) - conj (primeMark : ℂ)‖ ≤ 2 := by
    simpa only [norm_conj, Circle.norm_coe, one_add_one_eq_two] using
      norm_sub_le (primeMark : ℂ) (conj (primeMark : ℂ))
  let e := ((primeMark : ℂ) - conj (primeMark : ℂ)) * v + v ^ 2
  have he : ‖e‖ < 17/64 := by
    calc
      ‖e‖ ≤ ‖((primeMark : ℂ) - conj (primeMark : ℂ)) * v‖ + ‖v^2‖ := norm_add_le _ _
      _ ≤ 2 * ‖v‖ + ‖v‖^2 := by rw [norm_mul, norm_pow]; gcongr
      _ < 17/64 := by nlinarith [mul_self_lt_mul_self (norm_nonneg v) hv]
  change 47/64 < (originalDen73 v).re
  rw [originalDen73_expand, sub_re, one_re]
  change 47/64 < 1-e.re
  linarith [Complex.re_le_norm e]

/-- At every height and every Dottie zoom, adjoining this Euler factor
(division by the signed denominator) preserves the zeros of any numerator. -/
theorem removing_norm73_preserves_disk_zeros (F : ℂ → ℂ) {T : ℝ} {level : ℕ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (dottieScaledRightCenter T level) (dottieScaledRadius level)) :
    F w / originalDen73 ((73 : ℂ) ^ (-w)) = 0 ↔ F w = 0 := by
  have h := originalDen73_margin (dottieScaledRightDisk_strip hw).1.le
  have hn : originalDen73 ((73 : ℂ) ^ (-w)) ≠ 0 := by
    intro hd
    rw [hd, zero_re] at h
    norm_num at h
  simp [div_eq_zero_iff, hn]

#print axioms gaussian_primes_over_73
#print axioms conjugate_power_read
#print axioms conjugate_reflects_centerline
#print axioms places73_straddle_fold
#print axioms quartic_signs_at_both_places
#print axioms originalDen73_from_quartic
#print axioms originalDen73_exact
#print axioms originalDen73_margin
#print axioms removing_norm73_preserves_disk_zeros

end
end GaussianAngular73.DottieOrbit
