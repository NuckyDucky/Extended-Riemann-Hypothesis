import TertiaryCounts

namespace FieldTarget.PrimePairs.ChannelDyadic

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter MeasureTheory Real Set
open scoped Classical
noncomputable section

/-- The closed signed prefix of a prescribed finite prime sample. -/
def head (S : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ S, if log (n : ℝ) ≤ x then v n else 0

def sample (V : ℝ) : Finset ℕ := (Finset.range (⌊exp V⌋₊+1)).filter Nat.Prime

def density (S : Finset ℕ) (v : ℕ → ℝ) (y x : ℝ) : ℝ :=
  exp (-x) * (head S v x-y)^2

def variance (S : Finset ℕ) (v : ℕ → ℝ) (a b y : ℝ) : ℝ :=
  ∫ x in Icc a b, density S v y x

def VarBudget (v : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, ∃ y : ℝ,
    variance (sample ((1+δ)*U)) v (U-log 2) ((1+δ)*U) y ≤ exp (κ*U)

theorem head_measurable (S : Finset ℕ) (v : ℕ → ℝ) : Measurable (head S v) := by
  unfold head
  refine Finset.measurable_sum _ fun n _ => ?_
  convert (measurable_const.indicator (measurableSet_Ici (a := log (n : ℝ))) :
      Measurable ((Ici (log (n : ℝ))).indicator (fun _ => v n))) using 1
  funext x
  by_cases hx : log (n : ℝ) ≤ x <;> simp [hx]

theorem head_abs_le (S : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) :
    |head S v x| ≤ ∑ n ∈ S, |v n| := by
  unfold head
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  split_ifs <;> simp

theorem density_nonneg (S : Finset ℕ) (v : ℕ → ℝ) (y x : ℝ) : 0 ≤ density S v y x := by
  unfold density
  positivity

theorem density_integrable (S : Finset ℕ) (v : ℕ → ℝ) (a b y : ℝ) :
    IntegrableOn (density S v y) (Icc a b) := by
  let B := (∑ n ∈ S, |v n|) + |y|
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hi : IntegrableOn (fun _ => exp (-a) * B^2) (Icc a b) :=
    continuous_const.integrableOn_Icc
  refine Integrable.mono' hi
    ((measurable_exp.comp measurable_neg).mul
      (((head_measurable S v).sub measurable_const).pow_const 2)).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  refine ae_of_all _ fun x hx => ?_
  have hbound : |head S v x - y| ≤ B := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by simpa only [B, abs_neg] using add_le_add_left (head_abs_le S v x) |y|)
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg S v y x), density]
  apply mul_le_mul (exp_le_exp.mpr (neg_le_neg hx.1)) _ (sq_nonneg _) (exp_nonneg _)
  calc
    _ = |head S v x-y|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hbound 2

theorem ae_avoid_endpoints :
    ∀ᵐ x : ℝ ∂volume, ∀ n : ℕ, x ≠ log (n : ℝ) ∧ x ≠ log (n : ℝ) + log 2 := by
  rw [ae_all_iff]
  intro n
  exact (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ log (n : ℝ)).and
    (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ log (n : ℝ) + log 2)

theorem score_eq (v : ℕ → ℝ) :
    score v = fun m => ∑ n ∈ cellIndices m, if n.Prime then v n else 0 := by
  funext m
  rw [score, shell, Finset.sum_filter]

theorem window_eq_prefix (v : ℕ → ℝ) {x V : ℝ} (hxV : x ≤ V)
    (hx : ∀ n : ℕ, x ≠ log (n : ℝ) ∧ x ≠ log (n : ℝ) + log 2) :
    window (fun n => if n.Prime then v n else 0) (exp x) =
      head (sample V) v x - head (sample V) v (x-log 2) := by
  rw [window_eq_sum _ (exp_nonneg _), ← Finset.sum_filter]
  have hr : Finset.range (⌊exp x⌋₊+1) ⊆ Finset.range (⌊exp V⌋₊+1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (exp_le_exp.mpr hxV)))
  have hf :
      ((Finset.range (⌊exp x⌋₊+1)).filter
        (fun n : ℕ => exp x/2 ≤ (n : ℝ) ∧ (n : ℝ) < exp x)).filter Nat.Prime =
      (sample V).filter (fun n : ℕ => exp x/2 ≤ (n : ℝ) ∧ (n : ℝ) < exp x) := by
    ext n
    simp only [sample, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, hi⟩, hp⟩ => ⟨⟨hr h, hp⟩, hi⟩,
      fun ⟨⟨_, hp⟩, hi⟩ =>
        ⟨⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hi.2.le)), hi⟩, hp⟩⟩
  rw [hf, head, head, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hp : n.Prime := (Finset.mem_filter.mp hn).2
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hp.pos
  have hUpper : (n : ℝ) < exp x ↔ log (n : ℝ) ≤ x := by
    rw [← log_lt_iff_lt_exp hnpos]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hx n).1.symm⟩
  have hExp : exp (x-log 2) = exp x / 2 := by
    rw [exp_sub, exp_log (by norm_num : (0:ℝ) < 2)]
  have hLower : exp x / 2 ≤ (n : ℝ) ↔ ¬ log (n : ℝ) ≤ x-log 2 := by
    rw [← hExp, ← le_log_iff_exp_le hnpos, not_le]
    exact ⟨fun h => lt_of_le_of_ne h (by intro h'; apply (hx n).2; linarith), le_of_lt⟩
  simp only [hUpper, hLower]
  have hm : x-log 2 ≤ x := sub_le_self _ (log_nonneg (by norm_num))
  by_cases h₁ : log (n : ℝ) ≤ x
  · by_cases h₂ : log (n : ℝ) ≤ x-log 2 <;> simp [h₁, h₂]
  · have h₂ : ¬log (n : ℝ) ≤ x-log 2 := fun h => h₁ (h.trans hm)
    simp [h₁, h₂]

theorem positive_le_density (v : ℕ → ℝ) {x V : ℝ} (hxV : x ≤ V) (y : ℝ)
    (hx : ∀ n : ℕ, x ≠ log (n : ℝ) ∧ x ≠ log (n : ℝ) + log 2) :
    max (logWindow (fun n => if n.Prime then v n else 0) (1/2) x) 0 ≤
      1 + density (sample V) v y x + (1/2)*density (sample V) v y (x-log 2) := by
  rw [logWindow, window_eq_prefix v hxV hx]
  have he : exp (-(1/2:ℝ)*x)^2 = exp (-x) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hs : (1/2)*exp (-(x-log 2)) = exp (-x) := by
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  apply max_le
  · unfold density
    rw [add_assoc, ← mul_assoc, hs]
    let A := head (sample V) v x - y
    let B := head (sample V) v (x-log 2) - y
    let e := exp (-(1/2:ℝ)*x)
    have hv : head (sample V) v x - head (sample V) v (x-log 2) = A-B := by dsimp [A,B]; ring
    rw [hv, ← he]
    change (A-B)*e ≤ 1 + (e^2*A^2 + e^2*B^2)
    nlinarith only [sq_nonneg (e*A-1/2), sq_nonneg (e*B+1/2)]
  · linarith only [density_nonneg (sample V) v y x, density_nonneg (sample V) v y (x-log 2)]

theorem shifted_density_integral (S : Finset ℕ) (v : ℕ → ℝ) (y : ℝ)
    {a b d : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x => density S v y (x+d)) (Icc a b) ∧
    (∫ x in Icc a b, density S v y (x+d)) = variance S v (a+d) (b+d) y := by
  have hab' : a+d ≤ b+d := add_le_add_left hab d
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab,
      IntervalIntegrable.comp_add_right_iff, intervalIntegrable_iff_integrableOn_Icc_of_le hab']
    exact density_integrable S v _ _ y
  · rw [variance, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le hab',
      ← integral_Icc_eq_integral_Ioc]

theorem variance_mono (S : Finset ℕ) (v : ℕ → ℝ) (y : ℝ) {a b c d : ℝ}
    (ha : a ≤ c) (hb : d ≤ b) : variance S v c d y ≤ variance S v a b y :=
  setIntegral_mono_set (density_integrable S v a b y)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun x _ => density_nonneg S v y x))
    (ae_of_all _ (Icc_subset_Icc ha hb))

/-- Signed dyadic scores are controlled by the centered raw prime prefix variance. -/
theorem area_le_variance (v : ℕ → ℝ) {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) (y : ℝ) :
    positiveAreaCellSum (score v) (1/2) U V ≤
      (V-U) + 2 * variance (sample V) v (U-log 2) V y := by
  let S := sample V
  let X := variance S v (U-log 2) V y
  let f := density S v y
  let F := fun x => 1 + f x + (1/2) * f (x-log 2)
  let g := fun x => max (logWindow (fun n => if n.Prime then v n else 0) (1/2) x) 0
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hi₁ : IntegrableOn f (Icc U V) := density_integrable S v _ _ _
  have hi₀ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc U V) :=
    continuous_const.integrableOn_Icc
  obtain ⟨hi₂, hs⟩ := shifted_density_integral S v y (d := -log 2) hUV
  have hi₂' : IntegrableOn (fun x => (1/2:ℝ) * f (x-log 2)) (Icc U V) := by
    change Integrable (fun x => (1/2:ℝ) * f (x-log 2)) (volume.restrict (Icc U V))
    simpa only [sub_eq_add_neg, f] using hi₂.const_mul (1/2:ℝ)
  have hiF : IntegrableOn F (Icc U V) := (hi₀.add hi₁).add hi₂'
  have hae : ∀ᵐ x ∂volume.restrict (Icc U V), g x ≤ F x := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ae_avoid_endpoints] with x hx hxUV
    exact positive_le_density v hxUV.2 y hx
  have hmg : Measurable g := (logWindow_measurable _ _).max measurable_const
  have hig : IntegrableOn g (Icc U V) := by
    apply Integrable.mono' hiF hmg.aestronglyMeasurable
    filter_upwards [hae] with x hx
    have hnonneg : 0 ≤ g x := le_max_right _ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hx
  have h₁ : variance S v U V y ≤ X := variance_mono S v y (sub_le_self _ hlog) le_rfl
  have h₂ : variance S v (U-log 2) (V-log 2) y ≤ X :=
    variance_mono S v y le_rfl (sub_le_self _ hlog)
  have hX : 0 ≤ X := integral_nonneg (density_nonneg S v y)
  have hconst : (∫ _ : ℝ in Icc U V, (1:ℝ)) = V-U := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hUV,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hF : (∫ x in Icc U V, F x) = V-U + variance S v U V y +
      (1/2) * variance S v (U-log 2) (V-log 2) y := by
    change (∫ x in Icc U V, (((fun _ : ℝ => (1:ℝ)) + f : ℝ → ℝ) x) + (1/2)*f (x-log 2)) = _
    rw [integral_add (hi₀.add hi₁) hi₂']
    simp only [Pi.add_apply]
    rw [integral_add hi₀ hi₁, hconst, integral_const_mul]
    rw [show (∫ x in Icc U V, f (x-log 2)) = variance S v (U-log 2) (V-log 2) y by
      simpa only [sub_eq_add_neg, f] using hs]
    rfl
  rw [score_eq, positiveAreaCellSum_eq_integral _ (by norm_num : (0:ℝ)<1/2) hU hUV]
  refine (integral_mono_ae hig hiF hae).trans ?_
  rw [hF]
  change V-U + variance S v U V y + (1/2)*variance S v (U-log 2) (V-log 2) y ≤ V-U + 2*X
  linarith only [h₁, h₂, hX]

theorem area_of_variance (v : ℕ → ℝ) (h : VarBudget v) : CofinalPositiveCellArea (score v) := by
  intro κ hk hk'
  obtain ⟨δ, hd, hbudget⟩ := h (κ/2) (by linarith) (by linarith)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (TertiaryWindow.linear_absorption δ κ hd hk)
  refine ⟨δ, hd, fun t => ?_⟩
  obtain ⟨U, hU, y, hy⟩ := hbudget (max (max t b) (4/κ))
  have hU₁ := (le_max_left _ _).trans hU
  have hUt := (le_max_left _ _).trans hU₁
  have hUb := (le_max_right _ _).trans hU₁
  have hUk : 4/κ ≤ U := (le_max_right _ _).trans hU
  have hu : 0 ≤ U := (div_nonneg (by norm_num) hk.le).trans hUk
  have hv : U ≤ (1+δ)*U := by nlinarith only [mul_nonneg hd.le hu]
  refine ⟨U, hUt, hu, (area_le_variance v hu hv y).trans ?_⟩
  have h3 : 3 ≤ exp (κ/2*U) := by
    have h4 := (div_le_iff₀ hk).mp hUk
    linarith only [add_one_le_exp (κ/2*U), h4]
  have hpow : exp (κ*U) = exp (κ/2*U) * exp (κ/2*U) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hpow]
  calc
    _ ≤ 3 * exp (κ/2*U) := by linarith only [hb U hUb, hy]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (exp_nonneg _)

theorem supplied_erh_of_variance
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      VarBudget (weight (base L) L)) : ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro K _ _
  refine all_fields_of_peaks ?_ K
  intro L _ _ _ root inc
  exact (peak_iff_area (base L) L).mpr (area_of_variance _ (h L root inc))

end
end FieldTarget.PrimePairs.ChannelDyadic

#print axioms FieldTarget.PrimePairs.ChannelDyadic.head_measurable
#print axioms FieldTarget.PrimePairs.ChannelDyadic.head_abs_le
#print axioms FieldTarget.PrimePairs.ChannelDyadic.density_nonneg
#print axioms FieldTarget.PrimePairs.ChannelDyadic.density_integrable
#print axioms FieldTarget.PrimePairs.ChannelDyadic.ae_avoid_endpoints
#print axioms FieldTarget.PrimePairs.ChannelDyadic.score_eq
#print axioms FieldTarget.PrimePairs.ChannelDyadic.window_eq_prefix
#print axioms FieldTarget.PrimePairs.ChannelDyadic.positive_le_density
#print axioms FieldTarget.PrimePairs.ChannelDyadic.shifted_density_integral
#print axioms FieldTarget.PrimePairs.ChannelDyadic.variance_mono
#print axioms FieldTarget.PrimePairs.ChannelDyadic.area_le_variance
#print axioms FieldTarget.PrimePairs.ChannelDyadic.area_of_variance
#print axioms FieldTarget.PrimePairs.ChannelDyadic.supplied_erh_of_variance
