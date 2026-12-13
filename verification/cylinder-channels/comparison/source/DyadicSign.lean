import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.MellinTransform

noncomputable section
open Complex Filter Set Asymptotics Topology MeasureTheory
namespace FieldTarget.CylinderDyadic

/-- The running imbalance of the odd and even columns of a two-column cylinder. -/
def bit (n : ℕ) : ℂ := if n % 2 = 1 then 1 else 0

def paint (n : ℕ) : ℂ := if n % 2 = 1 then 1 else -1

theorem imbalance (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, paint k = bit n := by
  induction n with
  | zero => simp [bit]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    by_cases h : n % 2 = 1
    · simp [paint, bit, h, show (n+1)%2 ≠ 1 by omega]
    · simp [paint, bit, h, show (n+1)%2 = 1 by omega]

def sensor (t : ℝ) := (Ioi (1 : ℝ)).indicator (fun u => bit ⌊u⌋₊) t

theorem sensor_bound (t : ℝ) : ‖sensor t‖ ≤ 1 := by
  by_cases h : t ∈ Ioi (1 : ℝ)
  · simp only [sensor, indicator_of_mem h, bit]
    split <;> simp
  · simp [sensor, h]

theorem regular {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent sensor (-s) ∧ DifferentiableAt ℂ (fun z => mellin sensor (-z)) s := by
  have hm : Measurable sensor := by
    unfold sensor
    have hbit : Measurable bit := measurable_of_countable bit
    exact Measurable.indicator (hbit.comp (show Measurable (fun t : ℝ => ⌊t⌋₊) by fun_prop)) measurableSet_Ioi
  have hl : LocallyIntegrableOn sensor (Ioi 0) volume :=
    ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall (fun t => by simpa using sensor_bound t))).locallyIntegrableOn _
  have ht : sensor =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) :=
    .of_bound 1 (Eventually.of_forall fun t => by simpa using sensor_bound t)
  obtain ⟨b,hb⟩ := exists_lt (-s).re
  have hz : sensor =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)]
      with t ht'
    simp [sensor, ht'.not_gt]
  exact ⟨mellinConvergent_of_isBigO_rpow hl ht (by simpa) hz hb,
    (mellin_differentiableAt_of_isBigO_rpow hl ht (by simpa) hz hb).comp s differentiableAt_id.neg⟩

private theorem split_sum {a : ℕ → ℂ} (ha : Summable a) :
    ∑' n, a n = (∑' k, a (2*k)) + ∑' k, a (2*k+1) :=
  (tsum_even_add_odd (f := a)
    (ha.comp_injective (i := fun n => 2*n) (by intro i j h; dsimp at h; omega))
    (ha.comp_injective (i := fun n => 2*n+1) (by intro i j h; dsimp at h; omega))).symm

private theorem above {s : ℂ} (hs : 1 < s.re) :
    s * mellin sensor (-s) = (1 - 2 * ((2:ℂ)^s)⁻¹) * riemannZeta s := by
  have hp : LSeriesSummable paint s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n _
    unfold paint
    split <;> simp
  have ho : LSeriesSummable 1 s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (by simp) hs
  have hi : LSeries paint s = s * mellin sensor (-s) := by
    rw [LSeries_eq_mul_integral paint (r:=0) le_rfl (by linarith) hp]
    · have he : (fun t : ℝ => (t:ℂ)^(-s-1) • sensor t) =
          (Ioi (1 : ℝ)).indicator (fun t => bit ⌊t⌋₊ * (t:ℂ)^(-(s+1))) := by
        funext t
        by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [ht, sensor, show -(s+1) = -s-1 by ring, mul_comm]
      rw [mellin, he, setIntegral_indicator measurableSet_Ioi]
      simp [imbalance]
    · apply IsBigO.of_bound 1
      filter_upwards with n
      rw [imbalance]
      unfold bit
      split <;> simp
  have he (k : ℕ) : LSeries.term 1 s (2*k) = ((2:ℂ)^s)⁻¹ * LSeries.term 1 s k := by
    by_cases hk : k = 0
    · simp [hk]
    have hpow : ((2:ℂ)*k)^s = (2:ℂ)^s * (k:ℂ)^s := by
      simpa using mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (Nat.cast_nonneg (α:=ℝ) k) s
    simp [hk, hpow]
    exact mul_comm _ _
  have even (k : ℕ) : LSeries.term paint s (2*k) = -(LSeries.term 1 s (2*k)) := by
    by_cases hk : k = 0 <;> simp [paint, hk, neg_div]
  have odd (k : ℕ) : LSeries.term paint s (2*k+1) = LSeries.term 1 s (2*k+1) := by
    simp [paint, show (2*k+1)%2 = 1 by omega]
  rw [← hi, ← LSeries_one_eq_riemannZeta hs, sub_mul, one_mul, eq_sub_iff_add_eq]
  unfold LSeries
  conv_lhs => lhs; rw [split_sum hp]
  conv_rhs => rw [split_sum ho]
  simp_rw [even, odd, he, tsum_neg, tsum_mul_left]
  ring

theorem dyadic_identity {s : ℂ} (hs : 0 < s.re) :
    (s-1) * (s * mellin sensor (-s)) = (1-2*((2:ℂ)^s)⁻¹) * riemannZeta₁ s := by
  have ha : AnalyticOnNhd ℂ (fun z => (z-1) * (z * mellin sensor (-z))) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (isOpen_lt continuous_const continuous_re)
    exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_id.mul (regular hz).2)).differentiableWithinAt
  have hb : AnalyticOnNhd ℂ (fun z => (1-2*((2:ℂ)^z)⁻¹) * riemannZeta₁ z) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (isOpen_lt continuous_const continuous_re)
    have hn := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2:ℂ) ≠ 0) : (2:ℂ) ≠ 0 ∨ z = 0)
    have hd : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ)^z) z := by fun_prop (disch := norm_num)
    exact ((differentiableAt_const (1:ℂ)).sub ((hd.inv hn).const_mul 2) |>.mul
      (differentiable_riemannZeta₁ z)).differentiableWithinAt
  have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 2) (by norm_num) (h2.mono ?_) hs
  intro z hz
  have hne : z ≠ 1 := by rintro rfl; simp at hz
  dsimp
  rw [above hz, riemannZeta_eq_inv_sub_mul hne]
  have := sub_ne_zero.mpr hne
  field_simp

theorem sensor_pos {x : ℝ} (hx : 0 < x) : 0 < (mellin sensor (-(x:ℂ))).re := by
  let f := fun t : ℝ => (t:ℂ)^(-(x:ℂ)-1) • sensor t
  have hi : IntegrableOn f (Ioi 0) volume := (regular (s:=x) hx).1
  change 0 < RCLike.re (∫ t in Ioi (0:ℝ), f t)
  rw [← integral_re hi]
  have hval (t : ℝ) (ht : 0 < t) :
      RCLike.re (f t) = if 1 < t ∧ ⌊t⌋₊ % 2 = 1 then t ^ (-x-1) else 0 := by
    have hpow : (t:ℂ)^(-(x:ℂ)-1) = ((t ^ (-x-1) : ℝ):ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; simp
    by_cases h : 1 < t <;> by_cases g : ⌊t⌋₊ % 2 = 1 <;> simp [f, sensor, bit, h, g, hpow]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi.re).mpr
  · have hm : 0 < volume (Ioo (1:ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
    apply hm.trans_le
    apply measure_mono
    intro t ht
    have hp := zero_lt_one.trans ht.1
    refine ⟨?_,hp⟩
    have hfloor : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff hp.le).mpr (by push_cast; constructor <;> linarith [ht.1,ht.2])
    change RCLike.re (f t) ≠ 0
    rw [hval t hp, ite_eq_left ⟨ht.1, by rw [hfloor]⟩]
    exact (Real.rpow_pos_of_pos hp _).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 ≤ RCLike.re (f t)
    rw [hval t ht]
    split
    · exact Real.rpow_nonneg (le_of_lt ht) _
    · exact le_rfl

theorem real_nonzero {x : ℝ} (hx : 0 < x) (hx' : x < 1) : riemannZeta x ≠ 0 := by
  intro hz
  have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1] at hz
  have hf := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (sub_ne_zero.mpr h1))
  have h := dyadic_identity (s:=x) hx
  rw [hf, mul_zero] at h
  have hm := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1))).resolve_left
    (Complex.ofReal_ne_zero.mpr hx.ne')
  exact (sensor_pos hx).ne' (by rw [hm]; rfl)

end FieldTarget.CylinderDyadic

#print axioms FieldTarget.CylinderDyadic.imbalance
#print axioms FieldTarget.CylinderDyadic.sensor_bound
#print axioms FieldTarget.CylinderDyadic.regular
#print axioms FieldTarget.CylinderDyadic.dyadic_identity
#print axioms FieldTarget.CylinderDyadic.sensor_pos
#print axioms FieldTarget.CylinderDyadic.real_nonzero
