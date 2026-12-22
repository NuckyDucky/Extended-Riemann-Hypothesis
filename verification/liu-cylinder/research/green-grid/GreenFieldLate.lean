import RouteAConverse
import GreenFieldCover

namespace GreenFieldLate
open FieldTarget FieldTarget.PrimePairs DyadicPrimeWindow Finset GreenFieldEnergy Real Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea

theorem area (f : ℕ → ℝ) {C ε U V : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hu : 0 ≤ U) (hv : U ≤ V)
    (hf : ∀ m ∈ cells U V, f m ≤ C * (m:ℝ)^(1/2+ε)) :
    pos f U V ≤ C * exp (ε*V) * (V-U) := by
  rw [← total_width hu hv, mul_sum, pos, positiveAreaCellSum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1,hlog,hle,hw⟩ := clip_bounds hu hm
  let l := clippedLogEndpoint U V m
  have hp : max (f m) 0 ≤ C * exp (l/2) * exp (ε*V) := by
    refine max_le ((hf m hm).trans ?_) (by positivity)
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr h1),mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    unfold l
    linarith only [hle,mul_le_mul_of_nonneg_left hlog he.le]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (cell_kernel_width (U := l) le_rfl
    (sub_nonneg.mp hw)) (le_max_right _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg (exp_pos _).le hw)).trans ?_
  have e : exp (l/2) * exp (-l/2) = 1 := by
    rw [← Real.exp_add, show l/2 + -l/2 = 0 by ring, exp_zero]
  change C * exp (l/2) * exp (ε*V) * (exp (-l/2) * width U V m) ≤ _
  exact le_of_eq (by linear_combination C * exp (ε*V) * width U V m * e)

theorem late (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (sharp : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C ≥ 0, ∃ N : ℕ, ∀ m ≥ N,
      |centeredSplitPrimeCellScore M m| ≤ C * (m:ℝ)^(1/2+ε)) : RouteA.late M := by
  intro κ δ hk hd
  let ε := min (κ/(2*(1+δ))) (1/4)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hg : ε*(2*(1+δ)) ≤ κ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  obtain ⟨C,hC,N,h⟩ := sharp ε he he'
  have lil : (fun u : ℝ => (C*δ)*u) =o[atTop] fun u => exp (κ/2*u) := by
    simpa using (isLittleO_rpow_exp_pos_mul_atTop (1:ℝ)
      (show 0 < κ/2 by positivity)).const_mul_left (C*δ)
  filter_upwards [eventually_ge_atTop (N:ℝ),lil.bound (by norm_num : (0:ℝ)<1)] with u hu hb
  have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hu
  have hv : u ≤ (1+δ)*u := by nlinarith
  have hm : N ≤ ⌊exp u⌋₊ := Nat.le_floor (hu.trans (by linarith [Real.add_one_le_exp u]))
  rw [← GreenFieldPulse.test _ _ _ (Real.exp_pos _)]
  refine (area _ hC he hu0 hv (fun m hmem =>
    (le_abs_self _).trans (h m (hm.trans (mem_Ico.mp hmem).1)))).trans ?_
  have hb' : C*δ*u ≤ exp (κ/2*u) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb)
  rw [show C * exp (ε*((1+δ)*u)) * ((1+δ)*u-u) = C*δ*u * exp (ε*((1+δ)*u)) by ring]
  refine (mul_le_mul_of_nonneg_right hb' (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hg hu0]

#print axioms area
#print axioms late
end GreenFieldLate
