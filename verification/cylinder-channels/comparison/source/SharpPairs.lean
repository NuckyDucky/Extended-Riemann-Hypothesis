import ChannelDyadic
import SignedPrimePairBlocks
import SignedPrimePairPeaks
import SignedPrimePairEndgame

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter Real ChannelDyadic MeasureTheory
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical
noncomputable section

def SharpScore (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m ≥ N,
    |score a m| ≤ C * (m : ℝ) ^ (1/2+ε)

private theorem absorb_linear (C : ℝ) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ U : ℝ in atTop, C * U * exp (κ/2*U) ≤ exp (κ*U) := by
  have lil : (fun U : ℝ => C * U) =o[atTop] fun U => exp (κ/2 * U) := by
    simpa only [Real.rpow_one] using
      (isLittleO_rpow_exp_pos_mul_atTop 1 (show 0 < κ/2 by positivity)).const_mul_left C
  filter_upwards [lil.bound (by norm_num : (0:ℝ) < 1)] with U hb
  have h1 : C * U ≤ exp (κ/2*U) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hb)
  refine (mul_le_mul_of_nonneg_right h1 (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

private theorem scale_square {s C x l U κ : ℝ} (hx : x ≤ (1+1)*U)
    (hl : x ≤ l) (hk : 0 < κ) (hs : |s| ≤ C * exp (x * (1/2+κ/8))) :
    exp (-l) * s^2 ≤ C^2 * exp (κ/2*U) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow] at h
  refine (mul_le_mul_of_nonneg_left h (exp_nonneg (-l))).trans ?_
  rw [mul_left_comm, sq (exp _), ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [hl, mul_le_mul_of_nonneg_left hx hk.le])) (sq_nonneg _)

variable {a : ℕ → ℝ}

theorem SharpScore.square (h : SharpScore a) {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) :
    ∀ᶠ U : ℝ in atTop, (∑ m ∈ cells U ((1+1)*U), mass U ((1+1)*U) m *
      (score a m)^2) ≤ exp (κ*U) := by
  obtain ⟨C,_,N,hN⟩ := h (κ/8) (by positivity) (by linarith)
  filter_upwards [absorb_linear (C^2) hk, eventually_ge_atTop (N:ℝ)] with U hb hu
  have hu0 : 0 ≤ U := (Nat.cast_nonneg N).trans hu
  let V := (1+1)*U
  have hv : U ≤ V := by unfold V; linarith
  have hsum : C^2 * U * exp (κ/2*U) =
      ∑ m ∈ cells U V, (C^2 * exp (κ/2*U))*width U V m := by
    rw [← mul_sum, total_width hu0 hv]
    unfold V
    ring
  refine le_trans ?_ hb
  rw [hsum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm1, ht, hl, hw⟩ := clip_bounds hu0 hm
  have hM : N ≤ m := (Nat.le_floor (hu.trans (by linarith [add_one_le_exp U]))).trans
    (mem_Ico.mp hm).1
  have hs := hN m hM
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hm1)] at hs
  refine (mul_le_mul_of_nonneg_right (mass_le U V m) (sq_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (scale_square ht hl hk hs) hw

theorem SharpScore.pairs (h : SharpScore a) : PairBudget a := by
  intro κ hk hk'
  refine ⟨1, one_pos, fun t => ?_⟩
  obtain ⟨U, hu, ht, hs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop t).and (h.square hk hk'))).exists
  exact ⟨U, ht, (total_square a hu).trans hs⟩

theorem SharpScore.far {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (h : SharpScore (weight K L)) {σ κ : ℝ} (hs : 0 ≤ σ) (hlt : σ < κ) (hk : κ < 1/2) :
    ∀ᶠ U : ℝ in atTop, ∀ H : ℕ, (H:ℝ) ≤ exp (σ*U) →
      |farIntegral (weight K L) H U ((1+1)*U)| ≤ exp (κ*U) := by
  let D := degreeSum K L
  have he : 0 < κ-σ := sub_pos.mpr hlt
  filter_upwards [eventually_ge_atTop (0:ℝ), h.square (show 0 < (κ-σ)/2 by positivity)
    (by linarith), absorb_diagonal (2*D) 1 (κ-σ) one_pos he] with U hu hsq hb H hH
  let V := (1+1)*U
  have hv : U ≤ V := by unfold V; linarith
  let S := ∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2
  have hp : 0 ≤ S := sum_nonneg fun m hm => mul_nonneg
    (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (sub_nonneg.mp (clip_bounds hu hm).2.2.2))))
    (sq_nonneg _)
  let E := exp (σ*U)
  have hE : 1 ≤ E := one_le_exp (by positivity)
  have hterm : (2*(H:ℝ)+1)*(D*V)^2*(V-U) ≤ 3*E*(D*V)^2*(V-U) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by change (H:ℝ) ≤ E at hH; linarith) (sq_nonneg _)) (sub_nonneg.mpr hv)
  have hw := band_window K L H hu hv
  have haux : |farIntegral (weight K L) H U V| ≤ S + 3*E*(D*V)^2*(V-U) := by
    rw [abs_sub_comm] at hw
    have hh := (abs_sub_le (farIntegral (weight K L) H U V) S 0)
    rw [sub_zero, sub_zero, abs_of_nonneg hp] at hh
    exact hh.trans (by rw [add_comm]; exact add_le_add le_rfl (hw.trans hterm))
  have hS : S ≤ exp ((κ-σ)/2*U) := hsq
  have hb' : exp ((κ-σ)/2*U) + 3*(D*V)^2*(V-U) ≤ exp ((κ-σ)*U) := by
    change (1/2 + (2*D*V)^2)*(V-U) + exp ((κ-σ)/2*U) ≤ _ at hb
    linarith only [hb,hv,mul_nonneg (sq_nonneg (D*V)) (sub_nonneg.mpr hv)]
  refine haux.trans ?_
  calc
    _ ≤ E * (exp ((κ-σ)/2*U) + 3*(D*V)^2*(V-U)) := by
      linarith only [hS, le_mul_of_one_le_left (exp_nonneg ((κ-σ)/2*U)) hE]
    _ ≤ E * exp ((κ-σ)*U) := mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hE)
    _ = exp (κ*U) := by unfold E; rw [← exp_add]; congr 1; ring

private def sharpPrefix (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ (range (m+1)).filter Nat.Prime, a n

private theorem sharpPrefix_step (m : ℕ) : sharpPrefix a m = score a m + sharpPrefix a (m/2) := by
  let S := (range (m+1)).filter Nat.Prime
  have hl : S.filter (fun n => m < 2*n) = shell m := by
    ext n
    simp only [S, shell, cellIndices, mem_filter]
    tauto
  have hr : S.filter (fun n => ¬ m < 2*n) = (range (m/2+1)).filter Nat.Prime := by
    ext n
    simp only [S, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega,hp⟩
    · rintro ⟨hle,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩

  have h := sum_filter_add_sum_filter_not S (fun n => m < 2*n) a
  rw [hl,hr] at h
  exact h.symm

private theorem prefix_bound (h : SharpScore a) {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, |sharpPrefix a m| ≤ D*(m:ℝ)^(1/2+r) := by
  obtain ⟨C,hC,N,hN⟩ := h r hr hr'
  let b := 1/2+r
  have hb : 0 < b := by unfold b; positivity
  let T := ∑ n ∈ range N, |sharpPrefix a n|
  have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 1 < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  let D := T + C * 2^b / (2^b-1)
  have hd0 : 0 < (2:ℝ)^b-1 := sub_pos.mpr ht
  have hD : T ≤ D := le_add_of_nonneg_right (by positivity)
  have hd := hT.trans hD
  have hbudget : C + D/2^b ≤ D := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < (2:ℝ)^b)]
    have eq : (D-T)*(2^b-1) = C * 2^b := by
      unfold D
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hd0.ne']
    linarith only [eq,mul_nonneg hT hd0.le]
  refine ⟨D,hd,fun m => ?_⟩
  change |sharpPrefix a m| ≤ D*(m:ℝ)^b
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      simp [sharpPrefix, Finset.sum_filter, Nat.not_prime_zero, Real.zero_rpow hb.ne']
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hn : m < N
    · have hsum : |sharpPrefix a m| ≤ T :=
        single_le_sum (f := fun n => |sharpPrefix a n|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      exact hsum.trans (hD.trans (le_mul_of_one_le_right hd
        (Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) hb.le)))
    have half : ((m/2 : ℕ):ℝ) ≤ (m:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self m 2
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) half hb.le
    rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)] at hp
    rw [sharpPrefix_step]
    refine (abs_add_le _ _).trans ((add_le_add (hN m (by omega))
      ((ih (m/2) (by omega)).trans (mul_le_mul_of_nonneg_left hp hd))).trans ?_)
    convert mul_le_mul_of_nonneg_right hbudget (by positivity : 0 ≤ (m:ℝ)^b) using 1
    ring

private theorem head_prefix (a : ℕ → ℝ) {x V : ℝ} (hx : x ≤ V) :
    ChannelDyadic.head (sample V) a x = sharpPrefix a ⌊exp x⌋₊ := by
  have he : (sample V).filter (fun n : ℕ => log (n:ℝ) ≤ x) = sample x := by
    ext n
    simp only [sample, mem_filter, mem_range, Nat.lt_succ_iff]
    by_cases hp : n.Prime
    · rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos), ← Nat.le_floor_iff (exp_nonneg x)]
      exact ⟨fun h => ⟨h.2,hp⟩, fun h => ⟨⟨h.1.trans (Nat.floor_mono (exp_le_exp.mpr hx)),hp⟩,h.1⟩⟩
    · simp [hp]
  rw [ChannelDyadic.head, ← sum_filter, he]
  rfl

theorem SharpScore.variance (h : SharpScore a) : VarBudget a := by
  intro κ hk hk'
  obtain ⟨D,hd,hD⟩ := prefix_bound h (show 0 < κ/8 by positivity) (by linarith)
  refine ⟨1,one_pos,fun t => ?_⟩
  obtain ⟨U,ht,hu,hb⟩ := ((eventually_ge_atTop t).and
    ((eventually_ge_atTop (log 2)).and (absorb_linear (2*D^2) hk))).exists
  let V := (1+1)*U
  have hu0 : 0 ≤ U := (log_nonneg (by norm_num)).trans hu
  have huv : U-log 2 ≤ V := by unfold V; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨U,ht,0,?_⟩
  let B := D^2 * exp (κ/2*U)
  have hpoint : ∀ x ∈ Set.Icc (U-log 2) V, density (sample V) a 0 x ≤ B := by
    intro x hx
    rw [density, sub_zero, head_prefix a hx.2]
    refine scale_square hx.2 le_rfl hk ((hD _).trans (mul_le_mul_of_nonneg_left ?_ hd))
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (exp_nonneg x))
      (by positivity : 0 ≤ 1/2+κ/8)
    rwa [Real.rpow_def_of_pos (exp_pos _), log_exp] at hh
  have hi : IntegrableOn (fun _ : ℝ => B) (Set.Icc (U-log 2) V) :=
    continuous_const.integrableOn_Icc
  have hg := setIntegral_mono_on (density_integrable (sample V) a (U-log 2) V 0)
    hi measurableSet_Icc hpoint
  refine hg.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_const, smul_eq_mul]
  have hle : V - (U-log 2) ≤ 2*U := by unfold V; linarith
  refine (mul_le_mul_of_nonneg_right hle (by unfold B; positivity : 0 ≤ B)).trans ?_
  unfold B
  linarith only [hb]

theorem SharpScore.area (h : SharpScore a) : CofinalPositiveCellArea (score a) :=
  area_of_variance a h.variance

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem SharpScore.blocks (h : SharpScore (weight K L)) :
    CofinalPositiveCellArea (blockScore K L) :=
  (square_block_area_iff K L).mpr h.area

theorem SharpScore.peaks (h : SharpScore (weight K L)) : PeakBudget (weight K L) :=
  (peak_iff_area K L).mpr h.area

theorem SharpScore.no_excess (h : SharpScore (weight K L)) : ¬ PersistentBlockExcess K L :=
  fun he => (persistent_block_excess_iff K L).mp he h.area

end
end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.SharpScore.square
#print axioms FieldTarget.PrimePairs.SharpScore.pairs
#print axioms FieldTarget.PrimePairs.SharpScore.far

#print axioms FieldTarget.PrimePairs.SharpScore.variance
#print axioms FieldTarget.PrimePairs.SharpScore.area


#print axioms FieldTarget.PrimePairs.SharpScore.blocks
#print axioms FieldTarget.PrimePairs.SharpScore.peaks
#print axioms FieldTarget.PrimePairs.SharpScore.no_excess
