import DyadicLogResidue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Basic

/-! Exact Mellin and shifted Laplace transforms of signed dyadic integer windows. -/

namespace DyadicPrimeWindow

open Complex Finset MeasureTheory Set
open scoped Classical

noncomputable section

/-- The contribution of `n`, with endpoints `n < x ≤ 2*n`. -/
def windowTerm (b : ℕ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (Ioc (n : ℝ) (2 * n)).indicator (fun _ ↦ b n)

/-- The signed count of integers `x / 2 ≤ n < x`. -/
def window (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, windowTerm b n x

theorem window_measurable (b : ℕ → ℝ) : Measurable (window b) :=
  Measurable.tsum fun _ ↦ measurable_const.indicator measurableSet_Ioc

private theorem windowTerm_eq_zero_of_index_ge (b : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : x ≤ n) :
    windowTerm b n x = 0 :=
  indicator_of_notMem (fun h : x ∈ Ioc (n : ℝ) (2 * n) ↦ not_lt_of_ge hx h.1) _

private theorem windowTerm_eq_zero_of_notMem (b : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hn : n ∉ range (⌊x⌋₊ + 1)) : windowTerm b n x = 0 := by
  have hIndex : ¬ n < ⌊x⌋₊ + 1 := fun h ↦ hn (mem_range.mpr h)
  have hfloor : ⌊x⌋₊ < n := by omega
  exact windowTerm_eq_zero_of_index_ge b ((Nat.floor_lt hx).mp hfloor).le

theorem window_eq_sum (b : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    window b x = ∑ n ∈ (range (⌊x⌋₊ + 1)).filter
      (fun n : ℕ ↦ x / 2 ≤ (n : ℝ) ∧ (n : ℝ) < x), b n := by
  rw [window, tsum_eq_sum (s := range (⌊x⌋₊ + 1)) (fun n hn ↦ windowTerm_eq_zero_of_notMem b hx hn),
    sum_filter]
  apply sum_congr rfl
  intro n _
  have he : x ≤ 2 * (n : ℝ) ↔ x / 2 ≤ n := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (n : ℝ)]
  rw [windowTerm, indicator_apply]
  simp [Set.mem_Ioc, he, and_comm]

/-- Absolute summability at 2 gives a quadratic bound for the signed count. -/
theorem window_abs_le_of_summable_at_two {b : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hb : LSeriesSummable (fun n ↦ (b n : ℂ)) 2) :
    |window b x| ≤ (∑' n, ‖LSeries.term (fun n ↦ (b n : ℂ)) 2 n‖) * x ^ 2 := by
  let S := (range (⌊x⌋₊ + 1)).filter (fun n : ℕ ↦ x / 2 ≤ (n : ℝ) ∧ (n : ℝ) < x)
  rw [window_eq_sum b hx]
  change |∑ n ∈ S, b n| ≤ _
  calc
    _ ≤ ∑ n ∈ S, |b n| := abs_sum_le_sum_abs b S
    _ ≤ ∑ n ∈ S, ‖LSeries.term (fun n ↦ (b n : ℂ)) 2 n‖ * x ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hBounds := (mem_filter.mp hn).2
      have hNe : n ≠ 0 := by
        intro he
        rw [he, Nat.cast_zero] at hBounds
        linarith [hBounds.1, hBounds.2]
      have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe)
      rw [LSeries.norm_term_eq, ite_eq_right hNe, norm_real, Real.norm_eq_abs,
        show (2 : ℂ).re = 2 by norm_num, ← Nat.cast_ofNat, Real.rpow_natCast]
      calc
        |b n| = |b n| / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero _ hn₀.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn₀.le hBounds.2.le _) (by positivity)
    _ = (∑ n ∈ S, ‖LSeries.term (fun n ↦ (b n : ℂ)) 2 n‖) * x ^ 2 := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.norm.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)) (sq_nonneg x)

private theorem windowTerm_summable (b : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ windowTerm b n x) :=
  summable_of_ne_finset_zero (s := range (⌊x⌋₊ + 1)) (fun _ hn ↦ windowTerm_eq_zero_of_notMem b hx hn)

private def atom (b : ℕ → ℝ) (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (windowTerm b n x : ℂ) * (x : ℂ) ^ (-s - 1)

private theorem atom_eq_indicator (b : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    atom b s n = (Ioc (n : ℝ) (2 * n)).indicator (fun x ↦ (b n : ℂ) * (x : ℂ) ^ (-s - 1)) := by
  funext x
  by_cases hx : x ∈ Ioc (n : ℝ) (2 * n) <;> simp [atom, windowTerm, hx]

private theorem atom_zero (b : ℕ → ℝ) (s : ℂ) : atom b s 0 = 0 := by
  rw [atom_eq_indicator]
  funext _
  simp

private theorem atom_integrable (b : ℕ → ℝ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (atom b s n) (Ioi 1) := by
  by_cases hn : n = 0
  · rw [hn, atom_zero]
    exact integrableOn_zero
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htail : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [sub_re, neg_re, one_re]; linarith) hn₀
  have hprod : IntegrableOn (fun x : ℝ ↦ (b n : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    htail.const_mul (b n : ℂ)
  rw [atom_eq_indicator]
  exact ((integrable_indicator_iff measurableSet_Ioc).2 (hprod.mono_set Ioc_subset_Ioi_self)).integrableOn

private theorem atom_integral (b : ℕ → ℝ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Ioi (1 : ℝ), atom b s n x = multiplier s * LSeries.term (fun n ↦ (b n : ℂ)) s n := by
  by_cases hn : n = 0
  · simp [hn, atom_zero, LSeries.term_zero]
  have hnPos := Nat.pos_of_ne_zero hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hRe : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hsub : Ioc (n : ℝ) (2 * n) ⊆ Ioi (1 : ℝ) :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hn₁)
  have hEndpoints : (n : ℝ) ≤ 2 * n := by linarith [hn₀.le]
  have hMul : ((2 : ℂ) * (n : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    exact_mod_cast (mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n) (-s))
  rw [atom_eq_indicator, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    integral_const_mul, ← intervalIntegral.integral_of_le hEndpoints,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_Ioi_cpow_of_lt hRe hn₀) hEndpoints,
    integral_Ioi_cpow_of_lt hRe hn₀, integral_Ioi_cpow_of_lt hRe (by positivity),
    sub_add_cancel, ofReal_mul, ofReal_ofNat, ofReal_natCast, hMul]
  simp only [multiplier, LSeries.term_of_ne_zero hn, cpow_neg, div_neg, neg_div, neg_neg]
  ring

private theorem atom_integral_norm_le (b : ℕ → ℝ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Ioi (1 : ℝ), ‖atom b s n x‖ ≤
      s.re⁻¹ * ‖LSeries.term (fun n ↦ (b n : ℂ)) s n‖ := by
  by_cases hn : n = 0
  · simp [hn, atom_zero, LSeries.term_zero]
  have hnPos := Nat.pos_of_ne_zero hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hsub : Ioc (n : ℝ) (2 * n) ⊆ Ioi (1 : ℝ) :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hn₁)
  have hRe : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hnorm : IntegrableOn (fun x : ℝ ↦ ‖(b n : ℂ) * (x : ℂ) ^ (-s - 1)‖) (Ioi (n : ℝ)) :=
    ((integrableOn_Ioi_cpow_of_lt hRe hn₀).const_mul (b n : ℂ)).norm
  simp_rw [atom_eq_indicator, norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  refine (setIntegral_mono_set hnorm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans ?_
  have he : ∫ x in Ioi (n : ℝ), ‖(b n : ℂ) * (x : ℂ) ^ (-s - 1)‖ =
      ‖(b n : ℂ)‖ * ∫ x in Ioi (n : ℝ), x ^ (-s.re - 1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hn₀.trans hx), sub_re, neg_re, one_re]
  rw [he, integral_Ioi_rpow_of_lt (by linarith) hn₀,
    show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg,
    Real.rpow_neg (Nat.cast_nonneg n), LSeries.norm_term_eq, ite_eq_right hn]
  ring_nf
  exact le_rfl

/-- The Mellin transform is the same Dirichlet series times the dyadic kernel. -/
theorem mellin_of_hasSum {b : ℕ → ℝ} {s F : ℂ} (hs : 0 < s.re)
    (hF : LSeriesHasSum (fun n ↦ (b n : ℂ)) s F) :
    ∫ x in Ioi (1 : ℝ), (window b x : ℂ) * (x : ℂ) ^ (-s - 1) = multiplier s * F := by
  have hnorm : Summable (fun n : ℕ ↦ ∫ x in Ioi (1 : ℝ), ‖atom b s n x‖) :=
    (hF.LSeriesSummable.norm.mul_left s.re⁻¹).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (atom_integral_norm_le b hs)
  have hpoint (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      (window b x : ℂ) * (x : ℂ) ^ (-s - 1) = ∑' n, atom b s n x := by
    have ht := windowTerm_summable b (zero_le_one.trans hx.le)
    have h := (Complex.ofRealCLM.hasSum ht.hasSum).mul_right ((x : ℂ) ^ (-s - 1))
    exact h.tsum_eq.symm
  calc
    _ = ∫ x in Ioi (1 : ℝ), ∑' n, atom b s n x := setIntegral_congr_fun measurableSet_Ioi hpoint
    _ = ∑' n, ∫ x in Ioi (1 : ℝ), atom b s n x :=
      (integral_tsum_of_summable_integral_norm (atom_integrable b hs) hnorm).symm
    _ = _ := by simp_rw [atom_integral b hs, tsum_mul_left, hF.tsum_eq]

/-- The weighted dyadic reading in the logarithmic variable. -/
def logWindow (b : ℕ → ℝ) (a u : ℝ) : ℝ := window b (Real.exp u) * Real.exp (-a * u)

theorem logWindow_measurable (b : ℕ → ℝ) (a : ℝ) : Measurable (logWindow b a) :=
  ((window_measurable b).comp Real.measurable_exp).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

theorem logWindow_growth {b : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hb : LSeriesSummable (fun n ↦ (b n : ℂ)) 2) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |logWindow b a u| ≤ C * Real.exp (2 * u) := by
  use ∑' n, ‖LSeries.term (fun n ↦ (b n : ℂ)) 2 n‖
  intro u hu
  rw [logWindow, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hExp : Real.exp (-a * u) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hu)
  calc
    _ ≤ |window b (Real.exp u)| := mul_le_of_le_one_right (abs_nonneg _) hExp
    _ ≤ _ := by
      rw [show Real.exp (2 * u) = (Real.exp u) ^ 2 by rw [two_mul, Real.exp_add, pow_two]]
      exact window_abs_le_of_summable_at_two (Real.exp_nonneg u) hb

/-- The exponential substitution moves the spectral input by `a`. -/
theorem logWindow_laplace_of_hasSum {b : ℕ → ℝ} {a : ℝ} {z F : ℂ}
    (hRe : 0 < (z + a).re) (hF : LSeriesHasSum (fun n ↦ (b n : ℂ)) (z + a) F) :
    ∫ u in Ioi (0 : ℝ), (logWindow b a u : ℂ) * exp (-z * u) = multiplier (z + a) * F := by
  rw [← mellin_of_hasSum hRe hF]
  have hchange := integral_comp_exp_Ioi
    (fun x : ℝ ↦ (window b x : ℂ) * (x : ℂ) ^ (-(z + a) - 1)) 0
  rw [Real.exp_zero] at hchange
  rw [← hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [logWindow, ofReal_mul, ofReal_exp, real_smul,
    cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← ofReal_log (Real.exp_pos u).le, Real.log_exp, ofReal_exp]
  rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

#print axioms window_eq_sum
#print axioms logWindow_growth
#print axioms mellin_of_hasSum
#print axioms logWindow_laplace_of_hasSum

end
end DyadicPrimeWindow
