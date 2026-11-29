import DyadicPoleData
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.landauWindow

/-! Cofinal positive area for the shifted dyadic prime window. The receiver
also accepts the negated reading when every pole in its half-plane is nonreal. -/

namespace DyadicPrimeWindow

open Set Filter MeasureTheory

noncomputable section

theorem poleData_neg_of_no_real {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hP : Deduction.PoleData g Φ Z) (hReal : ∀ z ∈ Z, z.im ≠ 0) :
    Deduction.PoleData (fun u => -g u) (fun s => -Φ s) Z := by
  refine {
    meas := hP.meas.neg
    growth := ?_
    laplace := ?_
    pos := hP.pos
    diff := hP.diff.neg
    iso := hP.iso
    pole := ?_ }
  · obtain ⟨C, hC⟩ := hP.growth
    exact ⟨C, fun u hu => by simpa only [abs_neg] using hC u hu⟩
  · intro s hs
    rw [hP.laplace s hs, ← integral_neg]
    simp only [Complex.ofReal_neg, neg_mul]
  · intro z hz
    obtain ⟨c, hc, _, R, hR, hEq⟩ := hP.pole z hz
    refine ⟨-c, neg_ne_zero.mpr hc, fun hi => (hReal z hz hi).elim, fun s => -R s, hR.neg, ?_⟩
    filter_upwards [hEq] with s hs
    rw [hs, neg_div]
    ring

/-- Positive area with a weight in logarithmic cutoff coordinates. -/
def windowPositiveArea (g : ℝ → ℝ) (θ δ U : ℝ) : ℝ :=
  ∫ u in Icc U ((1 + δ) * U), max (g u) 0 * Real.exp (-θ * u)

private theorem windowPositiveArea_integrable {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hP : Deduction.PoleData g Φ Z) (θ δ U : ℝ) (hU : 0 ≤ U) :
    IntegrableOn (fun u => max (g u) 0 * Real.exp (-θ * u)) (Icc U ((1 + δ) * U)) := by
  obtain ⟨C, hC⟩ := hP.growth
  have hM : Continuous (fun u : ℝ => C * Real.exp (2 * u) * Real.exp (-θ * u)) := by
    fun_prop
  have hg := hP.meas
  refine Integrable.mono' hM.integrableOn_Icc (by fun_prop) ?_
  apply (ae_restrict_iff' measurableSet_Icc).2
  refine Eventually.of_forall fun u hu => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hC u (hU.trans hu.1))

/-- Raising the exponent by `κ` discounts the entire window by at least
`exp (-κ * U)`. -/
theorem windowPositiveArea_discount {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hP : Deduction.PoleData g Φ Z) {θ κ δ U : ℝ} (hκ : 0 ≤ κ) (hU : 0 ≤ U) :
    windowPositiveArea g (θ + κ) δ U ≤
      Real.exp (-κ * U) * windowPositiveArea g θ δ U := by
  unfold windowPositiveArea
  rw [← integral_const_mul]
  refine setIntegral_mono_on (windowPositiveArea_integrable hP _ δ U hU)
    ((windowPositiveArea_integrable hP θ δ U hU).const_mul _) measurableSet_Icc fun u hu => ?_
  have hD := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.1 (neg_nonpos.mpr hκ))
  rw [show -(θ + κ) * u = -θ * u + -κ * u by ring, Real.exp_add]
  calc
    _ = (max (g u) 0 * Real.exp (-θ * u)) * Real.exp (-κ * u) := by ring
    _ ≤ (max (g u) 0 * Real.exp (-θ * u)) * Real.exp (-κ * U) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    _ = _ := by ring

/-- One bound at a fixed exponent, on cofinally many windows, supplies every
slack tolerance in the Landau hypothesis at that exponent. -/
theorem windowHypU_of_cofinal_area {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hP : Deduction.PoleData g Φ Z) {κ δ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ U₀ : ℝ, ∃ U ≥ U₀, windowPositiveArea g 0 δ U ≤ Real.exp (κ * U)) :
    Deduction.WindowHypU g κ δ := by
  intro η hη U₀
  obtain ⟨U, hStart, hArea⟩ := h (max U₀ 0)
  have hU : 0 ≤ U := (le_max_right _ _).trans hStart
  refine ⟨U, (le_max_left _ _).trans hStart, fun u => max (g u) 0,
    windowPositiveArea_integrable hP κ δ U hU, fun _ _ => ⟨le_max_right _ _, le_max_left _ _⟩, ?_⟩
  change windowPositiveArea g κ δ U ≤ _
  calc
    _ ≤ Real.exp (-κ * U) * windowPositiveArea g 0 δ U := by
      simpa only [zero_add] using windowPositiveArea_discount hP (θ := 0) hκ hU
    _ ≤ Real.exp (-κ * U) * Real.exp (κ * U) :=
      mul_le_mul_of_nonneg_left hArea (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (η * U) := Real.one_le_exp (mul_nonneg hη.le hU)

/-- A pole beyond the cutoff forces the unweighted positive area to exceed
the exponential budget on every sufficiently late window. -/
theorem pole_forces_eventual_positive_area {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hP : Deduction.PoleData g Φ Z) {κ δ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hδ : 0 < δ) {z : ℂ} (hz : z ∈ Z) (hre : κ < z.re) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, Real.exp (κ * U) < windowPositiveArea g 0 δ U := by
  by_contra! h
  have hW := windowHypU_of_cofinal_area hP hκ.le h
  exact (not_le_of_gt hre) (Deduction.landau_window hP hκ hκ₁ hδ hW z hz)

#print axioms poleData_neg_of_no_real
#print axioms windowPositiveArea_discount
#print axioms windowHypU_of_cofinal_area
#print axioms pole_forces_eventual_positive_area

end
end DyadicPrimeWindow
