import GreenQuatGuardPair

/-!
# Constants for the bridge Obstruction ⇒ (M), and the θ = 1/2 question

The bridge is proved by contraposition. Suppose S_L ≼_a T_L for L = 4D, and fix A and D. Take
η = log 2, C′ = (16AD + 1)·log 2 and θ = 2^{−Aw}. Write w = Lm + r with 0 ≤ r < L, so m = w / (4D)
(natural division). Then:

* count (`count_fits`): Lemma 32.3 gives at most J·2^{m+2r} ≤ 2^{m}·2^{m+2L} four-cycle summands. Fit
  allows 2^{⌊w/D⌋}, and 2m + 2L ≤ ⌊w/D⌋ once w ≥ 16D².
* denominator (`denominator_fits`): the truncation exponent H = (2A+2)w + 1 + 2m + 2L satisfies
  H ≤ (2A+9)w, which is Fit's common denominator, once w ≥ 8D + 1.
* error (`error_fits`): e^{−C′m} = 2^{−(16AD+1)m} ≤ 2^{−(2Aw+1)} once m ≥ 1, because
  w < 4D(m + 1).

`half_from_small`: an approximation of 2^{−Aw}·X modulo ℤ within ε gives an approximation of ½·X
modulo ℤ within 2^{Aw−1}·ε. Terms whose weight becomes an integer vanish modulo ℤ. So hardness at θ = ½
implies hardness at θ = 2^{−Aw}: θ = ½ is the stronger target, not the weaker one.

Only the arithmetic of the conversion is formalized here. The tensor steps (Lemma 32.3, the encoding
via `CylinderWire.crossing_eq`) are cited in BRIDGE-M.md.

No OpenAI definitions. Tensor geometry: none.
-/
namespace ClassChebotarev.ParameterMatch

/-- Count: 2m + 2L ≤ ⌊w/D⌋ with L = 4D, m = w/(4D), once w ≥ 16D². -/
theorem count_fits (D w : ℕ) (hD : 0 < D) (hw : 16 * D * D ≤ w) :
    2 * (w / (4 * D)) + 2 * (4 * D) ≤ w / D := by
  set q := w / (4 * D) with hq
  have h4D : 0 < 4 * D := by omega
  have hq1 : 4 * D ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le h4D]
    nlinarith
  have hmul : 4 * D * q ≤ w := by rw [hq]; exact Nat.mul_div_le w (4 * D)
  have hwD : 4 * q ≤ w / D := by
    rw [Nat.le_div_iff_mul_le hD]
    nlinarith
  omega

/-- Denominator: (2A+2)w + 1 + 2m + 2L ≤ (2A+9)w with L = 4D, once w ≥ 8D + 1. -/
theorem denominator_fits (A D w : ℕ) (hw : 8 * D + 1 ≤ w) :
    (2 * A + 2) * w + 1 + 2 * (w / (4 * D)) + 2 * (4 * D) ≤ (2 * A + 9) * w := by
  have hq : w / (4 * D) ≤ w := Nat.div_le_self w (4 * D)
  nlinarith

/-- Error: (16AD + 1)·m ≥ 2Aw + 1, once m = w/(4D) ≥ 1. -/
theorem error_fits (A D w : ℕ) (hD : 0 < D) (hm : 1 ≤ w / (4 * D)) :
    2 * A * w + 1 ≤ (16 * A * D + 1) * (w / (4 * D)) := by
  set q := w / (4 * D) with hq
  have h4D : 0 < 4 * D := by omega
  have hlt : w < q * (4 * D) + 4 * D := by
    rw [hq]; exact Nat.lt_div_mul_add h4D
  have h1 : 2 * A * w ≤ 2 * A * (q * (4 * D) + 4 * D) := Nat.mul_le_mul_left _ hlt.le
  have h2 : A * D ≤ A * D * q := Nat.le_mul_of_pos_right _ hm
  nlinarith [h1, h2, hm]

/-- Scaling an approximation modulo ℤ by a natural number k multiplies the error by k. -/
theorem scale_mod (k : ℕ) (x ε : ℝ) (z : ℤ) (h : |x - z| ≤ ε) :
    |(k : ℝ) * x - ((k * z : ℤ) : ℝ)| ≤ k * ε := by
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **θ = 1/2 is the stronger target.** Multiplying an approximation of 2^{−Aw}·y modulo ℤ by
2^{Aw−1} approximates y/2 modulo ℤ within 2^{Aw−1}·ε. -/
theorem half_from_small (A w : ℕ) (hAw : 1 ≤ A * w) (y approx ε : ℝ) (z : ℤ)
    (h : |((2:ℝ) ^ (A * w))⁻¹ * y - approx - z| ≤ ε) :
    ∃ z' : ℤ, |y / 2 - (2:ℝ) ^ (A * w - 1) * approx - z'| ≤ (2:ℝ) ^ (A * w - 1) * ε := by
  refine ⟨2 ^ (A * w - 1) * z, ?_⟩
  have e : (2:ℝ) ^ (A * w) = 2 * 2 ^ (A * w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0:ℝ) < 2 ^ (A * w - 1) := by positivity
  have key : y / 2 - (2:ℝ) ^ (A * w - 1) * approx - ((2 ^ (A * w - 1) * z : ℤ) : ℝ) =
      (2:ℝ) ^ (A * w - 1) * (((2:ℝ) ^ (A * w))⁻¹ * y - approx - z) := by
    rw [e]; push_cast; field_simp
  rw [key, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left h hpos.le

end ClassChebotarev.ParameterMatch

#print axioms ClassChebotarev.ParameterMatch.count_fits
#print axioms ClassChebotarev.ParameterMatch.denominator_fits
#print axioms ClassChebotarev.ParameterMatch.error_fits
#print axioms ClassChebotarev.ParameterMatch.scale_mod
#print axioms ClassChebotarev.ParameterMatch.half_from_small
