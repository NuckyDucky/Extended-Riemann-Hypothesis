import MinimalCompositumClosedWindows

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter MeasureTheory Set
open scoped Interval
open private pos_score from MinimalCompositumClosedWindows

noncomputable section

private abbrev primeWeight := relativeGoodPrimeScore CommutatorField Upper

private theorem area_eq_prime_integral {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V)
    (hstart : (46:ℝ) ≤ Real.exp U) :
    closedPrimeArea U V = ∫ u in Icc U V, max (logWindow primeWeight (1/2) u) 0 := by
  rw [← positiveArea_eq_closedPrimeArea,
    ← positiveAreaCellSum_eq_integral primeWeight (by norm_num : (0:ℝ)<1/2) hU hUV]
  unfold positiveAreaCellSum
  apply sum_congr rfl
  intro m hm
  have h46 : 46 ≤ m := (Nat.le_floor hstart).trans (Finset.mem_Ico.mp hm).1
  rw [relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 h46]

/-- A one-sided arithmetic bound on the prime product gives an explicit bound on every
late log window, after integration against the original critical weight. -/
theorem closedPrimeArea_le_of_ratio_bound {ε C U V : ℝ} {M : ℕ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hU : 0 ≤ U) (hUV : U ≤ V)
    (hstart : (M:ℝ)+47 ≤ Real.exp U)
    (hratio : ∀ m ≥ M, Real.log (max 1 (cellPrimeProductRatio m)) ≤
      C * Real.exp ((1/2+ε)*Real.log (m:ℝ))) :
    closedPrimeArea U V ≤ (8*C/ε) * (Real.exp (ε*V) - Real.exp (ε*U)) := by
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have h46 : (46:ℝ) ≤ Real.exp U := by linarith only [hstart,hM0]
  rw [area_eq_prime_integral hU hUV h46]
  calc
    _ ≤ ∫ u in Icc U V, 8*C*Real.exp (ε*u) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ le_max_right _ _)
        (show Continuous (fun u : ℝ ↦ 8*C*Real.exp (ε*u)) by fun_prop).integrableOn_Icc
      apply (ae_restrict_iff' measurableSet_Icc).2
      refine Eventually.of_forall fun u hu ↦ ?_
      let m := ⌈Real.exp u⌉₊-1
      have he : m+1 = ⌈Real.exp u⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.exp_pos u))
      have lo : (m:ℝ) < Real.exp u := by
        have hh := Nat.ceil_lt_add_one (Real.exp_nonneg u)
        rw [← he, Nat.cast_add, Nat.cast_one] at hh
        linarith
      have hi : Real.exp u ≤ ((m+1:ℕ):ℝ) := by rw [he]; exact Nat.le_ceil _
      have hm : M ≤ m ∧ 46 ≤ m := by
        have h := hstart.trans (Real.exp_le_exp.mpr hu.1)
        push_cast at hi
        have hm' : (M:ℝ) ≤ m := by linarith
        have h46' : (46:ℝ) ≤ m := by linarith only [hi,h,hM0]
        exact ⟨by exact_mod_cast hm',by exact_mod_cast h46'⟩
      have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hlog : Real.log (m:ℝ) ≤ u := (Real.log_le_iff_le_exp hmpos).mpr lo.le
      have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1/2+ε))
      have hterm := (hratio m hm.1).trans (mul_le_mul_of_nonneg_left hx hC)
      change max (logWindow primeWeight (1/2) u) 0 ≤ 8*C*Real.exp (ε*u)
      have hwindow : max (logWindow primeWeight (1/2) u) 0 =
          (8*Real.log (max 1 (cellPrimeProductRatio m))) * Real.exp (-(1/2)*u) := by
        rw [← pos_score, relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 hm.2,
          max_mul_of_nonneg _ _ (Real.exp_nonneg _), zero_mul, logWindow, window_eq_cellSum _ lo hi]
      rw [hwindow]
      calc 8*Real.log (max 1 (cellPrimeProductRatio m))*Real.exp (-(1/2)*u) ≤
              (8*(C*Real.exp ((1/2+ε)*u)))*Real.exp (-(1/2)*u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm (by norm_num)) (Real.exp_nonneg _)
           _ = _ := by
             rw [show 8*(C*Real.exp ((1/2+ε)*u))*Real.exp (-(1/2)*u) =
                    8*C*(Real.exp ((1/2+ε)*u)*Real.exp (-(1/2)*u)) by ring, ← Real.exp_add]
             congr 2
             ring
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hUV,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp hε.ne',
        integral_exp, smul_eq_mul]
      ring

/-- At fixed width one, the arithmetic estimate at ε=η/4 supplies every sufficiently
late window. The bound specifies a starting height for any requested η. -/
theorem closedPrimeArea_double_le {η C U : ℝ} {M : ℕ} (hη : 0 < η) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hstart : (M:ℝ)+47 ≤ Real.exp U)
    (habsorb : (2/η)*Real.log (max 1 (32*C/η)) ≤ U)
    (hratio : ∀ m ≥ M, Real.log (max 1 (cellPrimeProductRatio m)) ≤
      C * Real.exp ((1/2+η/4)*Real.log (m:ℝ))) :
    closedPrimeArea U (2*U) ≤ Real.exp (η*U) := by
  have he : 0 < η/4 := by linarith
  have hh := closedPrimeArea_le_of_ratio_bound he hC hU (by linarith : U ≤ 2*U) hstart hratio
  have hpre : 8*C/(η/4) = 32*C/η := by ring
  have harg : η/4*(2*U) = η*U/2 := by ring
  rw [hpre,harg] at hh
  have hcoef : 32*C/η ≤ Real.exp (η*U/2) := by
    apply (le_max_right 1 _).trans
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp
    have h := mul_le_mul_of_nonneg_left habsorb hη.le
    field_simp [hη.ne'] at h
    linarith
  calc closedPrimeArea U (2*U) ≤ (32*C/η)*Real.exp (η*U/2) :=
         hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (by positivity))
       _ ≤ Real.exp (η*U/2)*Real.exp (η*U/2) :=
         mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exponent_zero_of_near_sqrt_ratio
    (hratio : ∀ ε : ℝ, 0 < ε → ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      Real.log (max 1 (cellPrimeProductRatio m)) ≤ C * Real.exp ((1/2+ε)*Real.log (m:ℝ))) :
    cofinalPrimeAreaExponent = 0 := by
  apply cofinalRelativeNonsplitArea_iff_exponent_zero.mp
  intro η hη _hη
  obtain ⟨C,hC,M,hM⟩ := hratio (η/4) (by linarith)
  refine ⟨1,by norm_num,?_⟩
  intro t
  let U := max (max t 0) (max (Real.log ((M:ℝ)+47)) ((2/η)*Real.log (max 1 (32*C/η))))
  have hut : t ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hu0 : 0 ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  have hstart : (M:ℝ)+47 ≤ Real.exp U :=
    (Real.log_le_iff_le_exp (by positivity)).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hconst : (2/η)*Real.log (max 1 (32*C/η)) ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U,hut,hu0,?_⟩
  rw [positiveArea_eq_closedPrimeArea, show (1+1:ℝ)=2 by norm_num]
  exact closedPrimeArea_double_le hη hC hu0 hstart hconst hM

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_le_of_ratio_bound
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_double_le
#print axioms FieldTarget.MinimalCompositum.exponent_zero_of_near_sqrt_ratio
