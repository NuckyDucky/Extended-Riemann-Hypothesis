import FixedDottieTwo

/-! # Dyadic decomposition of the field measurements

Each new shell contributes a finite log moment. The pole correction occurs
only once, at the starting value. The total mass above shell N is bounded
from the absolutely convergent Dedekind value at two.
-/

namespace FieldTarget.FixedDottieMesh

open Complex MeasureTheory Metric Filter Finset
open DedekindZetaZeroFree.AbelianQuotient
open scoped Topology Interval

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def radialShell (j : ℕ) : ℝ := radialMass K (2^j) (2^(j+1))

def momentShell (a : Address) (k j : ℕ) : ℂ :=
  (∫ x in (2:ℝ)^j..2^(j+1), foldedMellinLogWeight k (point a) x *
    ((Theta.mixedThetaPair K).f x - (Theta.mixedThetaPair K).f₀)) / k.factorial

def poleCorrection (a : Address) (k : ℕ) : ℂ :=
  (Theta.mixedThetaPair K).f₀ * ((-1)^k / (point a)^(k+1) + 1 / (1 - point a)^(k+1))

private theorem log_integrable (k : ℕ) (w : ℂ) {S : ℝ} (hS : 1 ≤ S) :
    IntervalIntegrable (fun x => foldedMellinLogWeight k w x *
      ((Theta.mixedThetaPair K).f x - (Theta.mixedThetaPair K).f₀)) volume 1 S := by
  have hi : IntegrableOn (fun t : ℝ => (Theta.mixedThetaPair K).f t -
      (Theta.mixedThetaPair K).f₀) (Set.Ioi 1) := by
    simpa only [sub_self, cpow_zero, one_mul] using
      DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
        (Theta.mixedThetaPair K) (Theta.mixedThetaPair_k K) 1
  have hlog : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) [[(1 : ℝ), S]] := by
    rw [Set.uIcc_of_le hS]
    exact Complex.continuous_ofReal.comp_continuousOn fun x hx =>
      (Real.continuousAt_log (zero_lt_one.trans_le hx.1).ne').continuousWithinAt
  have hweight : ContinuousOn (foldedMellinLogWeight k w) [[(1 : ℝ), S]] := by
    unfold foldedMellinLogWeight
    exact ((hlog.pow k).mul (continuousOn_const.mul hlog).cexp).add
      ((hlog.neg.pow k).mul (continuousOn_const.mul hlog).cexp)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr
    (hi.mono_set (fun _ hx => hx.1))).continuousOn_mul hweight

theorem momentShell_eq_sub (a : Address) (k j : ℕ) :
    momentShell K a k j = momentJet K (2^(j+1)) a k - momentJet K (2^j) a k := by
  rw [momentJet, momentJet, sub_sub_sub_cancel_right, ← sub_div,
    intervalIntegral.integral_interval_sub_left
      (log_integrable K k (point a) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      (log_integrable K k (point a) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))]
  rfl

theorem momentJet_eq_shells (a : Address) (k N : ℕ) :
    momentJet K (2^N) a k = ∑ j ∈ range N, momentShell K a k j - poleCorrection K a k := by
  simp_rw [momentShell_eq_sub]
  rw [sum_range_sub (fun j => momentJet K (2^j) a k)]
  have h₀ : momentJet K (2^0) a k = -poleCorrection K a k := by
    simp only [momentJet, pow_zero, intervalIntegral.integral_same, zero_div, zero_sub, poleCorrection]
  rw [h₀]
  abel

theorem radialShell_nonneg (j : ℕ) : 0 ≤ radialShell K j := by
  have hj : (2 : ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg_of_forall hj (fun _ => norm_nonneg _))

theorem radialShell_sum (N m : ℕ) :
    ∑ j ∈ range m, radialShell K (j+N) =
      thetaTail K (2^N) - thetaTail K (2^(m+N)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hS : (1 : ℝ) ≤ 2^(m+N) := one_le_pow₀ (by norm_num)
    have hST : (2 : ℝ)^(m+N) ≤ 2^(m+N+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    rw [sum_range_succ, ih, Nat.succ_add, thetaTail_split K hS hST, radialShell]
    abel

theorem radialShell_hasSum (N : ℕ) :
    HasSum (fun j => radialShell K (j+N)) (thetaTail K (2^N)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => radialShell_nonneg K _) _).mpr
  have ht := (thetaTail_tendsto K).comp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat N))
  simp_rw [radialShell_sum]
  simpa only [Function.comp_def, sub_zero] using
    (tendsto_const_nhds (x := thetaTail K (2^N))).sub ht

theorem radialShell_tail_le (N : ℕ) :
    ∑' j, radialShell K (j+N) ≤ twoMass K / 2^N := by
  rw [(radialShell_hasSum K N).tsum_eq]
  exact thetaTail_le_twoMass K (one_le_pow₀ (by norm_num))

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.momentShell_eq_sub
#print axioms FieldTarget.FixedDottieMesh.momentJet_eq_shells
#print axioms FieldTarget.FixedDottieMesh.radialShell_nonneg
#print axioms FieldTarget.FixedDottieMesh.radialShell_sum
#print axioms FieldTarget.FixedDottieMesh.radialShell_hasSum
#print axioms FieldTarget.FixedDottieMesh.radialShell_tail_le
