import LiuDyadicSplitCount
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace FieldTarget.LiuStepFive

open Filter Finset MeasureTheory Set
open scoped Topology Classical

noncomputable section

/-- A normalized Riesz remainder that tends to zero supplies all four fixed-tolerance readings. -/
theorem eventually_four_readings_of_normalized_remainder {F : ℝ → ℝ} {κ H E : ℝ}
    (hE : 0 < E)
    (h : Tendsto (fun x ↦ (F x - (κ * x * (Real.log x - 1) + H * x)) / x) atTop (𝓝 0)) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |F x - (κ * x * (Real.log x - 1) + H * x)| ≤ E * x := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h E hE)
  filter_upwards [eventually_ge_atTop (max 1 Y₀)] with Y hY
  have h1 : 1 ≤ Y := (le_max_left _ _).trans hY
  intro x hx
  have hYx : Y ≤ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> linarith
  have hx0 : 0 < x := zero_lt_one.trans_le (h1.trans hYx)
  have hx₀ : Y₀ ≤ x := (le_max_right _ _).trans (hY.trans hYx)
  have he := hY₀ x hx₀
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx0] at he
  exact ((div_lt_iff₀ hx0).mp he).le

/-- A tail-integral representation of the normalized remainder gives the four readings. -/
theorem eventually_four_readings_of_tail_integral {F g : ℝ → ℝ} {κ H E : ℝ}
    (hE : 0 < E) (hTail : ∀ᶠ x : ℝ in atTop,
      (F x - (κ * x * (Real.log x - 1) + H * x)) / x = -(∫ t in Ioi x, g t)) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |F x - (κ * x * (Real.log x - 1) + H * x)| ≤ E * x := by
  apply eventually_four_readings_of_normalized_remainder hE
  have h : Tendsto (fun x : ℝ ↦ -(∫ t in Ioi x, g t)) atTop (𝓝 0) := by
    simpa only [neg_zero, id_eq] using (tendsto_integral_Ioi_zero (f := g) (μ := volume) tendsto_id).neg
  apply h.congr'
  filter_upwards [hTail] with x hx
  exact hx.symm

/-- The unscaled fixed-field Riesz reading of the native norm-regrouped coefficients. -/
def fixedFieldRieszReading (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  (TauCeti.rieszSum (fun n ↦ (numberFieldMangoldt K n : ℂ)) x).re

theorem splitReading_one_eq_fixedFieldRieszReading (K : Type) [Field K] [NumberField K] (x : ℝ) :
    splitReading K 1 x =
      ((Module.finrank ℚ K : ℝ)⁻¹) * fixedFieldRieszReading K x := by
  let d := (Module.finrank ℚ K : ℝ)
  have hcoeff : (fun n ↦ (splitResidueClass K 1 n : ℂ)) =
      ((d⁻¹ : ℝ) : ℂ) • (fun n ↦ (numberFieldMangoldt K n : ℂ)) := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    rw [splitResidueClass_eq_native, ite_eq_left (Subsingleton.elim _ _), div_eq_mul_inv, mul_comm]
  rw [splitReading, hcoeff, TauCeti.rieszSum_smul, Complex.mul_re]
  simp [fixedFieldRieszReading, d]

/-- The native modulus-one split reading inherits the fixed-field tail estimate after scaling. -/
theorem eventually_splitReading_one_accuracy (K : Type) [Field K] [NumberField K]
    {g : ℝ → ℝ} {H E : ℝ} (hE : 0 < E)
    (hTail : ∀ᶠ x : ℝ in atTop,
      (fixedFieldRieszReading K x - (x * (Real.log x - 1) + H * x)) / x = -(∫ t in Ioi x, g t)) :
    let κ := (Module.finrank ℚ K : ℝ)⁻¹
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |splitReading K 1 x - (κ * x * (Real.log x - 1) + (H * κ) * x)| ≤ E * x := by
  let d := (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have he := eventually_four_readings_of_tail_integral (F := fixedFieldRieszReading K)
    (g := g) (κ := 1) (H := H) (E := E * d) (mul_pos hE hd) (by simpa using hTail)
  change ∀ᶠ Y : ℝ in atTop, ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
    |splitReading K 1 x - (d⁻¹ * x * (Real.log x - 1) + (H * d⁻¹) * x)| ≤ E * x
  filter_upwards [he] with Y hY x hx
  rw [splitReading_one_eq_fixedFieldRieszReading]
  change |d⁻¹ * fixedFieldRieszReading K x -
    (d⁻¹ * x * (Real.log x - 1) + (H * d⁻¹) * x)| ≤ E * x
  have heq : d⁻¹ * fixedFieldRieszReading K x -
      (d⁻¹ * x * (Real.log x - 1) + (H * d⁻¹) * x) =
      d⁻¹ * (fixedFieldRieszReading K x - (1 * x * (Real.log x - 1) + H * x)) := by ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ d⁻¹ * (E * d * x) := mul_le_mul_of_nonneg_left (hY x hx) (inv_nonneg.mpr hd.le)
    _ = _ := by field_simp [hd.ne']

/-- The fixed-field tail identity gives the actual dyadic split count at modulus one. -/
theorem eventually_split_count_one_of_tail_integral (K : Type) [Field K] [NumberField K]
    [IsGalois ℚ K] {g : ℝ → ℝ} {H : ℝ}
    (hTail : ∀ᶠ x : ℝ in atTop,
      (fixedFieldRieszReading K x - (x * (Real.log x - 1) + H * x)) / x = -(∫ t in Ioi x, g t)) :
    ∀ᶠ Y : ℝ in atTop, (Module.finrank ℚ K : ℝ)⁻¹ / 32 * (Y / Real.log Y) ≤
      ((dyadicSplitPrimes K 1 Y).card : ℝ) := by
  let κ := (Module.finrank ℚ K : ℝ)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  let E := κ / 192
  have hE : 0 < E := div_pos hκ (by norm_num)
  have he : 24 * E ≤ κ / 8 := by dsimp [E]; linarith
  filter_upwards [eventually_split_count_of_four_readings K hκ,
    eventually_splitReading_one_accuracy K hE hTail] with Y hCount hRead
  exact hCount 1 (H * κ) E he hRead

#print axioms FieldTarget.LiuStepFive.eventually_four_readings_of_normalized_remainder
#print axioms FieldTarget.LiuStepFive.eventually_four_readings_of_tail_integral
#print axioms FieldTarget.LiuStepFive.splitReading_one_eq_fixedFieldRieszReading
#print axioms FieldTarget.LiuStepFive.eventually_splitReading_one_accuracy
#print axioms FieldTarget.LiuStepFive.eventually_split_count_one_of_tail_integral

end
end FieldTarget.LiuStepFive
