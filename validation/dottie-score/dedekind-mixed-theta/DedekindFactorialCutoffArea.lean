import DedekindFactorialTwoCutoff

/-! A cofinal upper bound on the signed index supplies the two-cutoff
Mellin area. The discarded prime powers and the rounding fit inside the
same exponent allowance. -/

namespace FieldTarget

open DyadicPrimeWindow Finset MeasureTheory RampPrimeWindow Set
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

theorem relativeFullTwoCutoffScore_error {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |twoCutoffRamp (fun n ↦ -relativeRampWeight K L n) x - relativeGoodTwoCutoffScore K L x| ≤
        D * Real.exp (θ * Real.log (2 * x)) := by
  obtain ⟨C, hC, hPrefix⟩ := relativeGoodPrimePrefix_abs_error_sum K L hθ
  refine ⟨C / 2, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let N := ⌊2 * x⌋₊
  let e (n : ℕ) := numberFieldMangoldt K n - numberFieldMangoldt L n - relativeGoodPrimeScore K L n
  have hN : 1 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNlog : Real.log N ≤ Real.log (2 * x) := Real.log_le_log hN0 (Nat.floor_le (by positivity))
  rw [twoCutoffRamp_eq_sum _ hx0, relativeGoodTwoCutoffScore]
  simp_rw [relativeTwoCutoffCoefficient_eq_mangoldt, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ k ∈ range (N + 1), |e k * twoCutoffWeight (x / k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (N + 1), |e k| * (1 / 2) := by
      apply sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (twoCutoffWeight_bounds _).1]
      exact mul_le_mul_of_nonneg_left (twoCutoffWeight_bounds _).2 (abs_nonneg _)
    _ ≤ (C / 2) * Real.exp (θ * Real.log N) := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hPrefix N hN) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNlog (by linarith))) (by positivity)

/-- The arithmetic premise concerns one value at each cutoff on arbitrarily
late intervals in the logarithmic cutoff variable. -/
def RelativeFactorialCutoffWindowUpperBound (mask : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
      relativeFactorialTwoCutoffScore K L (mask (Real.exp u)) (Real.exp u) ≤
        C * Real.exp ((1 / 2 + ε) * u)

theorem relativeDedekindTwoCutoffArea_of_factorial_cutoff_bound
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] (mask : ℝ → ℕ)
    (hMask : ∀ x ≥ 2, ∀ p ∈ relativeGoodSplitPrimes K L ⌊2 * x⌋₊,
      p ∣ mask x ↔ rationalPrimeSplitsCompletely L p)
    (hWindow : RelativeFactorialCutoffWindowUpperBound K L mask) :
    RelativeDedekindTwoCutoffArea K L := by
  intro κ hκ _
  let ε := κ / 4
  let θ := 1 / 2 + ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hθ : 1 / 2 < θ := by dsimp only [θ]; linarith
  obtain ⟨η, hη, C, hC, hWin⟩ := hWindow ε hε
  obtain ⟨D, hD, hPrimePowers⟩ := relativeFullTwoCutoffScore_error K L hθ
  let δ := min η 1
  have hδ : 0 < δ := lt_min hη one_pos
  let ℓ := Real.log 2
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by norm_num)
  let d := (Module.finrank ℚ L : ℝ)
  let A := C + 5 * d * (ℓ + 2) + D * Real.exp (θ * ℓ)
  have hA : 0 ≤ A := by dsimp [A, d]; positivity
  refine ⟨δ, hδ, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hBound⟩ := hWin (max U₀ (max ℓ (8 * A * δ / κ ^ 2)))
  have hU₀ : U₀ ≤ U := (le_max_left _ _).trans hU
  have hUℓ : ℓ ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hU)
  have hU0 : 0 ≤ U := hℓ.trans hUℓ
  have hUA : 8 * A * δ / κ ^ 2 ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have hPoint (u : ℝ) (hu : u ∈ Icc U ((1 + δ) * U)) :
      max (logTwoCutoffRamp (relativeRampWeight K L) u) 0 ≤ A * Real.exp ((κ / 2) * U) := by
    have hu0 := hU0.trans hu.1
    let x := Real.exp u
    have hx : 2 ≤ x := calc
      _ = Real.exp ℓ := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hUℓ.trans hu.1)
    have hlog : Real.log (2 * x) = ℓ + u := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp]
    have hua : u ∈ Icc U ((1 + η) * U) :=
      ⟨hu.1, hu.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left η 1)) hU0)⟩
    have hExp : 1 ≤ Real.exp (θ * u) := Real.one_le_exp (mul_nonneg (by linarith) hu0)
    have hRounding : ℓ + u ≤ (ℓ + 2) * Real.exp (θ * u) := by
      have hθu := mul_le_mul_of_nonneg_right hθ.le hu0
      have huExp := Real.add_one_le_exp (θ * u)
      rw [add_mul]
      linarith only [hθu, huExp, le_mul_of_one_le_right hℓ hExp]
    have hRound := (relativeFactorialTwoCutoffScore_error K L hx (mask x) (hMask x hx)).2
    rw [hlog] at hRound
    have hP := (le_abs_self _).trans (hPrimePowers x (by linarith))
    rw [hlog, mul_add, Real.exp_add] at hP
    have hSum : twoCutoffRamp (fun n ↦ -relativeRampWeight K L n) x ≤ A * Real.exp (θ * u) := by
      unfold A
      rw [add_mul, add_mul, mul_assoc (5 * d)]
      linarith only [hBound u hua, hRound, hP,
        mul_le_mul_of_nonneg_left hRounding (by dsimp [d]; positivity : 0 ≤ 5 * d)]
    have hU2 : u ≤ 2 * U := by
      have hLim := mul_le_mul_of_nonneg_right (min_le_right η 1) hU0
      linarith only [hu.2, hLim]
    have hScale : Real.exp (θ * u) * Real.exp (-(1 / 2 : ℝ) * u) = Real.exp (ε * u) := by
      rw [← Real.exp_add, show θ * u + -(1 / 2 : ℝ) * u = ε * u by dsimp [θ]; ring]
    rw [logTwoCutoffRamp_eq]
    apply max_le _ (by positivity)
    calc
      _ ≤ (A * Real.exp (θ * u)) * Real.exp (-(1 / 2 : ℝ) * u) :=
        mul_le_mul_of_nonneg_right hSum (Real.exp_pos _).le
      _ = A * Real.exp (ε * u) := by rw [mul_assoc, hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        dsimp [ε]
        linarith only [mul_le_mul_of_nonneg_left hU2 (by positivity : 0 ≤ κ / 4)])) hA
  have hWidth : U ≤ (1 + δ) * U := by nlinarith [mul_nonneg hδ.le hU0]
  have hLength : δ * U * A ≤ Real.exp ((κ / 2) * U) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hκ)).mp hUA
    have hExp := Real.quadratic_le_exp_of_nonneg (mul_nonneg (by positivity : 0 ≤ κ / 2) hU0)
    calc
      _ = (8 * A * δ) * U / 8 := by ring
      _ ≤ (U * κ ^ 2) * U / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hU0) (by norm_num)
      _ = ((κ / 2) * U) ^ 2 / 2 := by ring
      _ ≤ _ := by linarith only [hExp, mul_nonneg (by positivity : 0 ≤ κ / 2) hU0]
  refine ⟨U, hU₀, ?_⟩
  simp only [windowPositiveArea, neg_zero, zero_mul, Real.exp_zero, mul_one]
  calc
    _ ≤ ∫ _u in Icc U ((1 + δ) * U), A * Real.exp ((κ / 2) * U) :=
      setIntegral_mono_of_nonneg (fun _ _ ↦ le_max_right _ _) hPoint continuous_const.integrableOn_Icc
    _ = (δ * U * A) * Real.exp ((κ / 2) * U) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hWidth, smul_eq_mul]
      ring
    _ ≤ _ := by
      rw [show κ * U = (κ / 2) * U + (κ / 2) * U by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hLength (Real.exp_pos _).le

#print axioms relativeFullTwoCutoffScore_error
#print axioms relativeDedekindTwoCutoffArea_of_factorial_cutoff_bound

end
end FieldTarget
