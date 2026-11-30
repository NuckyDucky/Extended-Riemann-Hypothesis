import TwoCutoffPoleData

/-! Cofinal upper bounds on the signed prefix sums supply the positive-area
budget for the two-cutoff zero criterion. -/

namespace RampPrimeWindow

open DyadicPrimeWindow (windowPositiveArea)
open MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- Cumulative upper bounds on arbitrarily late multiplicative windows.
The window width and the constant may depend on the exponent. -/
def CofinalWindowPrefixUpperBound (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ n : ℕ, ⌊Real.exp U⌋₊ ≤ n → n ≤ ⌊Real.exp ((1 + η) * U)⌋₊ →
      (∑ k ∈ Finset.range (n + 1), b k) ≤
        C * Real.exp ((1 / 2 + ε) * Real.log n)

theorem logTwoCutoffRamp_le_of_prefix_power_bound {f : ℕ → ℝ} {u ε C : ℝ}
    (hu : 0 ≤ u) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hPrefix : ∀ n : ℕ, ⌊Real.exp u⌋₊ ≤ n → n ≤ ⌊2 * Real.exp u⌋₊ →
      (∑ k ∈ Finset.range (n + 1), Λ k * (-f k)) ≤
        C * Real.exp ((1 / 2 + ε) * Real.log n)) :
    logTwoCutoffRamp f u ≤
      (C / 2) * Real.exp ((1 / 2 + ε) * Real.log 2) * Real.exp (ε * u) := by
  let ℓ := Real.log 2
  have hExp : 2 * Real.exp u = Real.exp (u + ℓ) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hx : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hOne : 1 ≤ ⌊Real.exp u⌋₊ :=
    (Nat.le_floor_iff (Real.exp_pos u).le).2 (by simpa only [Nat.cast_one] using hx)
  have hB (n : ℕ) (hlo : ⌊Real.exp u⌋₊ ≤ n) (hhi : n ≤ ⌊2 * Real.exp u⌋₊) :
      (∑ k ∈ Finset.range (n + 1), Λ k * (-f k)) ≤
        C * Real.exp ((1 / 2 + ε) * (u + ℓ)) := by
    have hn : (0 : ℝ) < n := by
      exact_mod_cast (Nat.one_pos.trans_le (hOne.trans hlo))
    have hN : (n : ℝ) ≤ Real.exp (u + ℓ) := by
      rw [← hExp]
      exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    have hNlog := (Real.log_le_iff_le_exp hn).2 hN
    exact (hPrefix n hlo hhi).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNlog (by linarith))) hC)
  have hRamp := twoCutoffRamp_le_of_window_prefix_bound (fun n ↦ -f n) hx hB
  have hScale : Real.exp ((1 / 2 + ε) * (u + ℓ)) * Real.exp (-(1 / 2 : ℝ) * u) =
      Real.exp ((1 / 2 + ε) * ℓ) * Real.exp (ε * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [logTwoCutoffRamp_eq]
  calc
    _ ≤ (C * Real.exp ((1 / 2 + ε) * (u + ℓ)) / 2) * Real.exp (-(1 / 2 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right hRamp (Real.exp_pos _).le
    _ = (C / 2) * (Real.exp ((1 / 2 + ε) * (u + ℓ)) * Real.exp (-(1 / 2 : ℝ) * u)) := by ring
    _ = _ := by rw [hScale, mul_assoc]

theorem cofinalTwoCutoffRampArea_of_window_prefix_upper_bound {f : ℕ → ℝ}
    (hPrefix : CofinalWindowPrefixUpperBound (fun n ↦ Λ n * (-f n))) :
    CofinalTwoCutoffRampArea f := by
  intro κ hκ _
  let ε := κ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨η, hη, C, hC, hWindows⟩ := hPrefix ε hε
  let δ := min (η / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδη : δ ≤ η / 2 := min_le_left _ _
  let ℓ := Real.log 2
  let A := (C / 2) * Real.exp ((1 / 2 + ε) * ℓ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨δ, hδ, fun U₀ ↦ ?_⟩
  let V := max U₀ (max 0 (max (2 * ℓ / η) (8 * A * δ / κ ^ 2)))
  obtain ⟨U, hV, hBound⟩ := hWindows V
  have hU₀ : U₀ ≤ U := (le_max_left _ _).trans hV
  have hU : 0 ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hV)
  have hL : 2 * ℓ / η ≤ U := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hV))
  have hAr : 8 * A * δ / κ ^ 2 ≤ U := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hV))
  have hPad : ℓ ≤ η / 2 * U := by
    have h := (div_le_iff₀ hη).mp hL
    linear_combination h / 2
  have hAbsorb : δ * U * A ≤ Real.exp ((κ / 2) * U) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hκ)).mp hAr
    have hE := Real.quadratic_le_exp_of_nonneg
      (mul_nonneg (by positivity : 0 ≤ κ / 2) hU)
    calc
      _ = (8 * A * δ) * U / 8 := by ring
      _ ≤ (U * κ ^ 2) * U / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hU) (by norm_num)
      _ = ((κ / 2) * U) ^ 2 / 2 := by ring
      _ ≤ _ := by linarith [mul_nonneg (by positivity : 0 ≤ κ / 2) hU]
  have hUpper (u : ℝ) (hu : u ∈ Icc U ((1 + δ) * U)) :
      max (logTwoCutoffRamp f u) 0 ≤ A * Real.exp ((κ / 2) * U) := by
    have hu0 : 0 ≤ u := hU.trans hu.1
    have hEnd : u + ℓ ≤ (1 + η) * U := by
      have hdU := mul_le_mul_of_nonneg_right hδη hU
      linarith only [hu.2, hPad, hdU]
    have h2 : 2 * Real.exp u = Real.exp (u + ℓ) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hPrefixAt (n : ℕ) (hlo : ⌊Real.exp u⌋₊ ≤ n) (hhi : n ≤ ⌊2 * Real.exp u⌋₊) :
        (∑ k ∈ Finset.range (n + 1), Λ k * (-f k)) ≤
          C * Real.exp ((1 / 2 + ε) * Real.log n) := by
      apply hBound n
      · exact (Nat.floor_mono (Real.exp_le_exp.mpr hu.1)).trans hlo
      · rw [h2] at hhi
        exact hhi.trans (Nat.floor_mono (Real.exp_le_exp.mpr hEnd))
    have hTwo : u ≤ 2 * U := by
      have h1 := mul_le_mul_of_nonneg_right hδ₁ hU
      linarith only [hu.2, h1]
    have hExp : Real.exp (ε * u) ≤ Real.exp ((κ / 2) * U) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hTwo hε.le).trans_eq (by dsimp [ε]; ring)
    exact max_le
      ((logTwoCutoffRamp_le_of_prefix_power_bound hu0 hε.le hC.le hPrefixAt).trans
        (mul_le_mul_of_nonneg_left hExp hA)) (by positivity)
  have hInterval : U ≤ (1 + δ) * U := by
    nlinarith [mul_nonneg hδ.le hU]
  refine ⟨U, hU₀, ?_⟩
  unfold windowPositiveArea
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  calc
    _ ≤ ∫ _u in Icc U ((1 + δ) * U), A * Real.exp ((κ / 2) * U) :=
      setIntegral_mono_of_nonneg (fun _ _ ↦ le_max_right _ _) hUpper
        continuous_const.integrableOn_Icc
    _ = (δ * U * A) * Real.exp ((κ / 2) * U) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hInterval, smul_eq_mul]
      ring
    _ ≤ Real.exp ((κ / 2) * U) * Real.exp ((κ / 2) * U) :=
      mul_le_mul_of_nonneg_right hAbsorb (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms logTwoCutoffRamp_le_of_prefix_power_bound
#print axioms cofinalTwoCutoffRampArea_of_window_prefix_upper_bound

end
end RampPrimeWindow
