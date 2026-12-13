import TertiaryCounts

namespace FieldTarget.PrimePairs.CellResidual

open DyadicPrimeWindow Filter Finset Real
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical
noncomputable section

/-- On all sufficiently late cells, the residual admits every exponent above one half. -/
def ResidualBound (f g : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
    |f m-d*g m| ≤ C*(m:ℝ)^(1/2+ε)

theorem area_le_scaled_area (f g : ℕ → ℝ) {d C ε U V : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hUV : U ≤ V)
    (h : ∀ m ∈ cells U V, |f m-d*g m| ≤ C*(m:ℝ)^(1/2+ε)) :
    positiveAreaCellSum f (1/2) U V ≤
      d*positiveAreaCellSum g (1/2) U V + C*(V-U)*exp (ε*V) := by
  let J (m : ℕ) := (exp (-(1/2:ℝ)*clippedLogEndpoint U V m) -
    exp (-(1/2:ℝ)*clippedLogEndpoint U V (m+1))) / (1/2:ℝ)
  have hArea (u : ℕ → ℝ) :
      positiveAreaCellSum u (1/2) U V = ∑ m ∈ cells U V, max (u m) 0 * J m := by
    unfold positiveAreaCellSum cells
    exact sum_congr rfl fun m _ => by dsimp only [J]; ring
  have hErr : C*(V-U)*exp (ε*V) = ∑ m ∈ cells U V, C*width U V m*exp (ε*V) := by
    rw [← total_width hU hUV, mul_sum, sum_mul]
  rw [hArea f, hArea g, hErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm₁, hlog, hl, hw⟩ := clip_bounds hU hm
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  have hlr : l ≤ r := sub_nonneg.mp hw
  have hJ₀ : 0 ≤ J m := by
    dsimp only [J]
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr (exp_le_exp.mpr _)
    change -(1/2:ℝ)*r ≤ -(1/2:ℝ)*l
    linarith only [hlr]
  have hJ : J m ≤ exp (-l/2)*width U V m := cell_kernel_width le_rfl hlr
  have hp : max (f m) 0 ≤ d*max (g m) 0 + |f m-d*g m| := by
    apply max_le
    · have hmax := mul_le_mul_of_nonneg_left (le_max_left (g m) 0) hd
      linarith only [le_abs_self (f m-d*g m), hmax]
    · exact add_nonneg (mul_nonneg hd (le_max_right _ _)) (abs_nonneg _)
  have hpow : exp (-l/2) * (m:ℝ)^(1/2+ε) ≤ exp (ε*V) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hm₁), ← exp_add]
    apply exp_le_exp.mpr
    change log (m:ℝ) ≤ l at hl
    nlinarith only [mul_le_mul_of_nonneg_left hlog hε, hl]
  have he : |f m-d*g m| * J m ≤ C*width U V m*exp (ε*V) := by
    calc
      _ ≤ (C*(m:ℝ)^(1/2+ε)) * (exp (-l/2)*width U V m) :=
        mul_le_mul (h m hm) hJ hJ₀ (by positivity)
      _ = (C*width U V m)*(exp (-l/2)*(m:ℝ)^(1/2+ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hw)
  calc
    _ ≤ (d*max (g m) 0 + |f m-d*g m|)*J m := mul_le_mul_of_nonneg_right hp hJ₀
    _ ≤ _ := by linarith only [he, show (d*max (g m) 0 + |f m-d*g m|)*J m =
      d*(max (g m) 0 * J m) + |f m-d*g m| * J m by ring]

theorem cofinal_of_residual (f g : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ResidualBound f g d) (hg : CofinalPositiveCellArea g) : CofinalPositiveCellArea f := by
  intro κ hk hk'
  obtain ⟨δ, hδ, hgood⟩ := hg (κ/2) (by linarith) (by linarith)
  let ε := κ/(4*(1+δ))
  have hε₀ : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε < 1/2 := by
    dsimp only [ε]
    rw [div_lt_iff₀ (show 0 < 4*(1+δ) by positivity)]
    linarith only [hk', hδ]
  obtain ⟨C, hC, M, hbound⟩ := h ε hε₀ hε₁
  obtain ⟨b, hb⟩ := eventually_atTop.mp (TertiaryWindow.linear_absorption δ κ hδ hk)
  refine ⟨δ, hδ, fun t => ?_⟩
  obtain ⟨U, hU, hu, hArea⟩ := hgood (max (max t b) (max (M:ℝ) (4*(d+C)/κ)))
  have hUt₀ := (le_max_left _ _).trans hU
  have hUt := (le_max_left _ _).trans hUt₀
  have hUb := (le_max_right _ _).trans hUt₀
  have hUM₀ := (le_max_right _ _).trans hU
  have hUM := (le_max_left _ _).trans hUM₀
  have hUC := (le_max_right _ _).trans hUM₀
  let V := (1+δ)*U
  have hv : U ≤ V := by dsimp only [V]; nlinarith only [mul_nonneg hδ.le hu]
  have hM : M ≤ ⌊exp U⌋₊ := Nat.le_floor (hUM.trans (by linarith only [add_one_le_exp U]))
  have hf := area_le_scaled_area f g hd hC hε₀.le hu hv (fun m hm =>
    hbound m (hM.trans (Finset.mem_Ico.mp hm).1))
  have hδU : V-U ≤ exp (κ/2*U) := hb U hUb
  have hεV : ε*V = κ/4*U := by
    have hδ' : (1+δ) ≠ 0 := ne_of_gt (by positivity)
    dsimp only [ε,V]
    field_simp
  have hE : d+C ≤ exp (κ/4*U) := by
    have h := (div_le_iff₀ hk).mp hUC
    linarith only [h, add_one_le_exp (κ/4*U), show U*κ = κ*U by ring]
  have hpow : exp (κ/2*U) ≤ exp (3*κ/4*U) := exp_le_exp.mpr (by
    nlinarith only [mul_nonneg hk.le hu])
  refine ⟨U, hUt, hu, hf.trans ?_⟩
  calc
    _ ≤ d*exp (3*κ/4*U) + C*exp (3*κ/4*U) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hArea.trans hpow) hd
      · rw [hεV, show C*exp (3*κ/4*U) = C*(exp (κ/2*U)*exp (κ/4*U)) by
          rw [← exp_add]; congr 2; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδU hC) (exp_nonneg _)
    _ = (d+C)*exp (3*κ/4*U) := by ring
    _ ≤ exp (κ/4*U)*exp (3*κ/4*U) := mul_le_mul_of_nonneg_right hE (exp_nonneg _)
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem residual_inverse (f g : ℕ → ℝ) {d : ℝ} (hd : 0 < d) (h : ResidualBound f g d) :
    ResidualBound g f d⁻¹ := by
  intro ε hε hε'
  obtain ⟨C, hC, M, hM⟩ := h ε hε hε'
  have hinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  refine ⟨d⁻¹*C, mul_nonneg hinv hC, M, fun m hm => ?_⟩
  have he : g m-d⁻¹*f m = -(d⁻¹*(f m-d*g m)) := by field_simp; ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg hinv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM m hm) hinv

theorem cofinal_iff_of_residual (f g : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (h : ResidualBound f g d) : CofinalPositiveCellArea f ↔ CofinalPositiveCellArea g :=
  ⟨cofinal_of_residual g f (inv_nonneg.mpr hd.le) (residual_inverse f g hd h),
    cofinal_of_residual f g hd.le h⟩

theorem not_cofinal_iff_persistent_excess (f : ℕ → ℝ) :
    ¬ CofinalPositiveCellArea f ↔
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        0 ≤ U ∧ exp (κ*U) < positiveAreaCellSum f (1/2) U ((1+δ)*U) := by
  constructor
  · intro h
    unfold CofinalPositiveCellArea at h
    push Not at h
    obtain ⟨κ,hκ,hκ',g⟩ := h
    refine ⟨κ,hκ,hκ',fun δ hδ => ?_⟩
    obtain ⟨t,ht⟩ := g δ hδ
    refine ⟨max t 0,fun U hU => ?_⟩
    have hu := (le_max_right t (0:ℝ)).trans hU
    exact ⟨hu, ht U ((le_max_left _ _).trans hU) hu⟩
  · rintro ⟨κ,hκ,hκ',g⟩ h
    obtain ⟨δ,hδ,hgood⟩ := h κ hκ hκ'
    obtain ⟨t,ht⟩ := g δ hδ
    obtain ⟨U,hU,_,hUbound⟩ := hgood t
    exact (ht U hU).2.not_ge hUbound

end
end FieldTarget.PrimePairs.CellResidual

#print axioms FieldTarget.PrimePairs.CellResidual.area_le_scaled_area
#print axioms FieldTarget.PrimePairs.CellResidual.cofinal_of_residual
#print axioms FieldTarget.PrimePairs.CellResidual.residual_inverse
#print axioms FieldTarget.PrimePairs.CellResidual.cofinal_iff_of_residual
#print axioms FieldTarget.PrimePairs.CellResidual.not_cofinal_iff_persistent_excess
