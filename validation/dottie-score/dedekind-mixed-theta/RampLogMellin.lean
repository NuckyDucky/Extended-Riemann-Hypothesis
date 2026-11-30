import DyadicLogMellin
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.MellinRamp
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.GchiGrowth
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.measurableGchi

/-! The centered theta-lift ramp in the same logarithmic coordinates as the
dyadic area test. The individual Mellin integral is the pinned `mellin_ramp`. -/

namespace RampPrimeWindow

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt Topology

noncomputable section

def coefficients (f : ℕ → ℝ) (n : ℕ) : ℂ := ((Λ n * f n : ℝ) : ℂ)

/-- The finite ramp, centered by its linear term at one. -/
def centeredRamp (f : ℕ → ℝ) (c x : ℝ) : ℝ :=
  (Deduction.ramp (fun n ↦ (f n : ℂ)) x).re - c * x

theorem centeredRamp_eq_sum (f : ℕ → ℝ) (c x : ℝ) :
    centeredRamp f c x =
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * f n * max (x / n - 1) 0) - c * x := by
  simp [centeredRamp, Deduction.ramp, Complex.re_sum, Complex.mul_re]

private theorem centeredRamp_coe (f : ℕ → ℝ) (c x : ℝ) :
    (centeredRamp f c x : ℂ) = Deduction.ramp (fun n ↦ (f n : ℂ)) x - (c : ℂ) * x := by
  simp only [centeredRamp_eq_sum, ofReal_sub, ofReal_mul, ofReal_sum, Deduction.ramp]

def logCenteredRamp (f : ℕ → ℝ) (c u : ℝ) : ℝ :=
  centeredRamp f c (Real.exp u) * Real.exp (-(1 / 2 : ℝ) * u)

theorem logCenteredRamp_measurable (f : ℕ → ℝ) (c : ℝ) : Measurable (logCenteredRamp f c) :=
  (((continuous_re.measurable.comp (Deduction.measurable_Gchi_ramp _)).sub
    (measurable_const.mul measurable_id)).comp Real.measurable_exp).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

theorem logCenteredRamp_growth {f : ℕ → ℝ} {B : ℝ} (hB : 0 < B) (hf : ∀ n, |f n| ≤ B)
    (c : ℝ) : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |logCenteredRamp f c u| ≤ C * Real.exp (2 * u) := by
  refine ⟨2 * B + |c|, fun u hu ↦ ?_⟩
  let x := Real.exp u
  have hx : 1 ≤ x := Real.one_le_exp hu
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hscale : Deduction.ramp (fun n ↦ (f n : ℂ)) x =
      (B : ℂ) * Deduction.ramp (fun n ↦ ((f n / B : ℝ) : ℂ)) x := by
    unfold Deduction.ramp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    have hBC : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
    field_simp [hBC]
  have hsmall (n : ℕ) : ‖((f n / B : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hB, div_le_one hB]
    exact hf n
  have hnorm : ‖Deduction.ramp (fun n ↦ (f n : ℂ)) x‖ ≤ (2 * B) * x ^ 2 := by
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left (Deduction.Gchi_growth_ramp _ hsmall hx) hB.le).trans_eq (by ring)
  have hxy : x ≤ x ^ 2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hsmallExp : Real.exp (-(1 / 2 : ℝ) * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu)
  rw [logCenteredRamp, abs_mul, abs_of_pos (Real.exp_pos _),
    show Real.exp (2 * u) = x ^ 2 by rw [two_mul, Real.exp_add, pow_two]]
  change |centeredRamp f c x| * _ ≤ _
  calc
    _ ≤ |centeredRamp f c x| := mul_le_of_le_one_right (abs_nonneg _) hsmallExp
    _ ≤ 2 * B * x ^ 2 + |c| * x := by
      unfold centeredRamp
      exact (abs_sub _ _).trans (add_le_add ((abs_re_le_norm _).trans hnorm)
        (by rw [abs_mul, abs_of_nonneg hx0]))
    _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (abs_nonneg c))

private def atom (f : ℕ → ℝ) (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  coefficients f n * (((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))

private theorem atom_integrable (f : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (atom f s n) (Ioi (1 : ℝ)) := by
  rcases n with _ | n
  · have hzero : atom f s 0 = 0 := by
      funext x
      simp [atom, coefficients]
    rw [hzero]
    simp [IntegrableOn]
  · apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [Deduction.mellin_ramp (n + 1) (by omega) s hs]
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hnC : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hnC))
      (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))

private theorem atom_integral (f : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ x in Ioi (1 : ℝ), atom f s n x = LSeries.term (coefficients f) s n / (s * (s - 1)) := by
  by_cases hn : n = 0
  · subst n; simp [atom, coefficients]
  · unfold atom
    rw [integral_const_mul, Deduction.mellin_ramp n (by omega) s hs,
      LSeries.term_of_ne_zero hn, cpow_neg]
    ring

private theorem atom_integral_norm (f : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ x in Ioi (1 : ℝ), ‖atom f s n x‖ =
      ‖LSeries.term (coefficients f) s n‖ / (s.re * (s.re - 1)) := by
  by_cases hn : n = 0
  · subst n; simp [atom, coefficients]
  have h := Deduction.mellin_ramp n (by omega) (s.re : ℂ) (by simpa using hs)
  have hUnit : ∫ x in Ioi (1 : ℝ), ‖(((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))‖ =
      (n : ℝ) ^ (-s.re) / (s.re * (s.re - 1)) := by
    apply ofReal_injective
    rw [← integral_complex_ofReal, ofReal_div, ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right _ _), ofReal_mul, ofReal_cpow hx0.le]
    simp
  simp_rw [atom, norm_mul (coefficients f n)]
  rw [integral_const_mul, hUnit, LSeries.norm_term_eq, ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg _)]
  ring

private theorem atom_hasSum (f : ℕ → ℝ) (s : ℂ) (x : ℝ) :
    HasSum (fun n ↦ atom f s n x) (Deduction.ramp (fun n ↦ (f n : ℂ)) x * (x : ℂ) ^ (-s - 1)) := by
  unfold Deduction.ramp
  rw [Finset.sum_mul]
  have hTerm (n : ℕ) : atom f s n x =
      (Λ n : ℂ) * (f n : ℂ) * ((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    simp [atom, coefficients, mul_assoc]
  simp_rw [← hTerm]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hn' : ⌊x⌋₊ + 1 ≤ n := Nat.le_of_not_lt (fun h ↦ hn (Finset.mem_range.mpr h))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxlt : x < n := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hn')
  have hz : max (x / n - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr ((div_lt_one hnpos).mpr hxlt).le)
  simp [atom, hz]

private theorem atom_norm_summable {f : ℕ → ℝ} {s F : ℂ} (hs : 1 < s.re)
    (hF : LSeriesHasSum (coefficients f) s F) :
    Summable (fun n : ℕ ↦ ∫ x in Ioi (1 : ℝ), ‖atom f s n x‖) := by
  have hnorm := hF.LSeriesSummable.norm.div_const (s.re * (s.re - 1))
  simp_rw [← atom_integral_norm f hs] at hnorm
  exact hnorm

theorem ramp_mellin_of_hasSum {f : ℕ → ℝ} {s F : ℂ} (hs : 1 < s.re)
    (hF : LSeriesHasSum (coefficients f) s F) :
    ∫ x in Ioi (1 : ℝ), Deduction.ramp (fun n ↦ (f n : ℂ)) x * (x : ℂ) ^ (-s - 1) =
      F / (s * (s - 1)) := by
  simp_rw [← (atom_hasSum f s _).tsum_eq]
  rw [← integral_tsum_of_summable_integral_norm (atom_integrable f hs) (atom_norm_summable hs hF)]
  simp_rw [atom_integral f hs, tsum_div_const, hF.tsum_eq]

private theorem ramp_mellin_integrable_of_hasSum {f : ℕ → ℝ} {s F : ℂ} (hs : 1 < s.re)
    (hF : LSeriesHasSum (coefficients f) s F) :
    IntegrableOn
      (fun x : ℝ ↦ Deduction.ramp (fun n ↦ (f n : ℂ)) x * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have hnorm := atom_norm_summable (s := s) hs hF
  simp_rw [← (atom_hasSum f s _).tsum_eq]
  have hAtom := atom_integrable f hs
  refine ⟨.tsum (fun n ↦ (hAtom n).1), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono (fun _ ↦ enorm_tsum_le_tsum_enorm)).trans_lt ?_
  rw [lintegral_tsum (fun n ↦ (hAtom n).1.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hAtom _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hnorm]
  exact ENNReal.ofReal_lt_top

private theorem logCenteredRamp_laplace_integrand (f : ℕ → ℝ) (c : ℝ) (z : ℂ) (u : ℝ) :
    let s := z + ((1 / 2 : ℝ) : ℂ)
    (logCenteredRamp f c u : ℂ) * exp (-z * u) =
      Real.exp u • ((centeredRamp f c (Real.exp u) : ℂ) * (Real.exp u : ℂ) ^ (-s - 1)) := by
  dsimp only
  rw [logCenteredRamp, ofReal_mul, ofReal_exp, real_smul,
    cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← ofReal_log (Real.exp_pos u).le, Real.log_exp, ofReal_exp]
  rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

theorem logUncenteredRamp_laplace_integrable_of_hasSum {f : ℕ → ℝ} {z F : ℂ}
    (hs : 1 < (z + ((1 / 2 : ℝ) : ℂ)).re)
    (hF : LSeriesHasSum (coefficients f) (z + ((1 / 2 : ℝ) : ℂ)) F) :
    IntegrableOn (fun u : ℝ ↦ (logCenteredRamp f 0 u : ℂ) * exp (-z * u)) (Ioi 0) := by
  have hcoe (x : ℝ) : (centeredRamp f 0 x : ℂ) = Deduction.ramp (fun n ↦ (f n : ℂ)) x := by
    simpa only [ofReal_zero, zero_mul, sub_zero] using centeredRamp_coe f 0 x
  simp_rw [logCenteredRamp_laplace_integrand, hcoe]
  apply (integrableOn_comp_exp_Ioi
    (fun x : ℝ ↦ Deduction.ramp (fun n ↦ (f n : ℂ)) x *
      (x : ℂ) ^ (-(z + ((1 / 2 : ℝ) : ℂ)) - 1)) 0).2
  rw [Real.exp_zero]
  exact ramp_mellin_integrable_of_hasSum hs hF

theorem logCenteredRamp_laplace_of_hasSum {f : ℕ → ℝ} {c : ℝ} {z F : ℂ}
    (hs : 1 < (z + ((1 / 2 : ℝ) : ℂ)).re)
    (hF : LSeriesHasSum (coefficients f) (z + ((1 / 2 : ℝ) : ℂ)) F) :
    let s := z + ((1 / 2 : ℝ) : ℂ)
    ∫ u in Ioi (0 : ℝ), (logCenteredRamp f c u : ℂ) * exp (-z * u) =
      (F - (c : ℂ) * s) / (s * (s - 1)) := by
  dsimp only
  let s := z + ((1 / 2 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := by rintro h; change 1 < s.re at hs; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by rintro h; change 1 < s.re at hs; rw [h] at hs; norm_num at hs
  have hInt := integral_comp_exp_Ioi (fun x : ℝ ↦ (centeredRamp f c x : ℂ) * (x : ℂ) ^ (-s - 1)) 0
  rw [Real.exp_zero] at hInt
  have heq : (∫ u in Ioi (0 : ℝ), (logCenteredRamp f c u : ℂ) * exp (-z * u)) =
      ∫ x in Ioi (1 : ℝ), (centeredRamp f c x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    simpa only [logCenteredRamp_laplace_integrand] using hInt
  rw [heq]
  have hSplit (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      (centeredRamp f c x : ℂ) * (x : ℂ) ^ (-s - 1) =
        Deduction.ramp (fun n ↦ (f n : ℂ)) x * (x : ℂ) ^ (-s - 1) - (c : ℂ) * (x : ℂ) ^ (-s) := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos hx).ne'
    rw [centeredRamp_coe, sub_mul, cpow_sub _ _ hx0, cpow_one]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hSplit]
  have ha : (-s).re < -1 := by rw [neg_re]; exact neg_lt_neg hs
  have hR := ramp_mellin_integrable_of_hasSum hs hF
  rw [integral_sub hR ((integrableOn_Ioi_cpow_of_lt ha one_pos).const_mul _),
    ramp_mellin_of_hasSum hs hF, integral_const_mul, integral_Ioi_cpow_of_lt ha one_pos]
  simp only [ofReal_one, one_cpow]
  change F / (s * (s - 1)) - (c : ℂ) * (-1 / (-s + 1)) =
    (F - (c : ℂ) * s) / (s * (s - 1))
  rw [show -s + 1 = -(s - 1) by ring]
  simp only [div_neg, neg_div, neg_neg]
  field_simp [hs0, sub_ne_zero.mpr hs1]

#print axioms centeredRamp_eq_sum
#print axioms ramp_mellin_of_hasSum
#print axioms logCenteredRamp_laplace_of_hasSum
#print axioms logUncenteredRamp_laplace_integrable_of_hasSum
#print axioms logCenteredRamp_growth

end
end RampPrimeWindow
