import FixedDottieMoments

/-! # A single radial allowance for the full matrix test

A bound E for the radial tail above S pays both for the missing part of the
outer-circle bound and for replacing the true jets by finite log moments.
The allowance is kept separate from the finite data.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Finset MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open scoped Interval

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def radialMass (S T : ℝ) : ℝ :=
  2 * (∫ x in S..T, ‖(Theta.mixedThetaPair K).f x - (Theta.mixedThetaPair K).f₀‖)

def finiteFieldCap (S : ℝ) : ℝ :=
  radialMass K 1 S + (65536 / 255) * ‖(Theta.mixedThetaPair K).f₀‖

theorem thetaTail_split {S T : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) :
    thetaTail K S = radialMass K S T + thetaTail K T := by
  have hi : IntegrableOn (fun x : ℝ => (Theta.mixedThetaPair K).f x -
      (Theta.mixedThetaPair K).f₀) (Ioi 1) := by
    simpa only [sub_self, Complex.cpow_zero, one_mul] using
      DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
        (Theta.mixedThetaPair K) (Theta.mixedThetaPair_k K) 1
  have hf : IntegrableOn (fun x : ℝ => ‖(Theta.mixedThetaPair K).f x -
      (Theta.mixedThetaPair K).f₀‖) (Ioi S) := (hi.mono_set (Ioi_subset_Ioi hS)).norm
  have hg := hf.mono_set (Ioi_subset_Ioi hST)
  unfold thetaTail radialMass
  rw [← mul_add, intervalIntegral.integral_interval_add_Ioi hf hg]

theorem fieldCap_split {S : ℝ} (hS : 1 ≤ S) :
    fieldCap K = finiteFieldCap K S + thetaTail K S := by
  change thetaTail K 1 + _ = _
  rw [thetaTail_split K le_rfl hS, finiteFieldCap, add_right_comm]

variable {d : ℕ}

/-- Only one upper estimate on the missing radial integral is needed. -/
theorem common_score_le {S : ℝ} (hS : 1 ≤ S) (a : Address) (b : Fin d → ℚ × ℚ) (m : ℕ)
    {E B : ℝ} (hE : thetaTail K S ≤ E) (hB : finiteFieldCap K S + E ≤ B) :
    score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) (fieldCap K) m ≤
      score (momentJet K S a) b (size a) (outer a) B m + cap b (size a) * (63 * E) := by
  have hcap : fieldCap K ≤ B := by
    rw [fieldCap_split K hS]
    exact (add_le_add le_rfl hE).trans hB
  have hc : 0 ≤ cap b (size a) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (size_pos a).le _)
  refine (score_le_add_cap_mul b (size_pos a).le (size_lt_outer a)
    (fun k _ => moment_jet_error K hS a k) hcap).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left ((truncation_sum_le K S a m).trans
    (mul_le_mul_of_nonneg_left hE (by norm_num))) hc

theorem common_score_iff (a : Address) (b : Fin d → ℚ × ℚ) (m : ℕ) (T : ℝ) :
    score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) (fieldCap K) m < T ↔
    ∃ S : ℕ, 1 ≤ S ∧ ∃ E : ℝ, thetaTail K S ≤ E ∧
      score (momentJet K S a) b (size a) (outer a) (finiteFieldCap K S + E) m +
        cap b (size a) * (63 * E) < T := by
  constructor
  · intro h
    obtain ⟨S, hS, hs⟩ := (moment_score_iff K a b (fieldCap K) m T).mp h
    refine ⟨S, hS, thetaTail K S, le_rfl, ?_⟩
    rwa [← fieldCap_split K (S := (S : ℝ)) (by exact_mod_cast hS)]
  · rintro ⟨S, hS, E, hE, hs⟩
    exact (common_score_le K (S := (S : ℝ)) (by exact_mod_cast hS) a b m hE le_rfl).trans_lt hs

theorem common_no_zero {S : ℝ} (hS : 1 ≤ S) (a : Address) (b : Fin d → ℚ × ℚ) (m : ℕ)
    {E B : ℝ} (hE : thetaTail K S ≤ E) (hB : finiteFieldCap K S + E ≤ B)
    (h : score (momentJet K S a) b (size a) (outer a) B m + cap b (size a) * (63 * E) < 1) :
    ∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0 :=
  no_zero (outer_diff K a) (fun z hz => outer_bound K a z (sphere_subset_closedBall hz))
    (size_lt_outer a) ((common_score_le K hS a b m hE hB).trans_lt h)

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.thetaTail_split
#print axioms FieldTarget.FixedDottieMesh.fieldCap_split
#print axioms FieldTarget.FixedDottieMesh.common_score_le
#print axioms FieldTarget.FixedDottieMesh.common_score_iff
#print axioms FieldTarget.FixedDottieMesh.common_no_zero
