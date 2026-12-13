import FieldGrowth
import SplitCorrection
import RationalShortPerron
import DedekindCenteredPrimeArea

namespace FieldTarget.PrimePairs.SplitPrefix

open ArtinPrimitiveRootsConjecture CylinderBand.Mellin Complex Filter DyadicPrimeWindow
open OAI.NumberTheory.ExtendedRiemannHypothesis SuperZetaResearch.RationalShortPerron
open scoped Classical Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {g : ℂ → ℂ}

def regular (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -logDeriv g z - splitCorrection K z

variable (hRH : DedekindZetaRH K) (hg : IsContinuation K g)
    (growth : ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n)

include hRH hg growth in
theorem pole : PerronPole (splitPrimeCoefficients K) (regular K g) := by
  refine ⟨fun _ hz => (splitPrime_hasSum K hz).LSeriesSummable, ?_, ?_, ?_⟩
  · intro z hz
    have he : NumberField.dedekindZeta K =ᶠ[𝓝 z] meromorphicZeta g := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)]
        with w hw using (hg.meromorphicZeta_eq hw).symm
    have hne : z ≠ 1 := by rintro rfl; simp at hz
    have hlin : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hlog : logDeriv (NumberField.dedekindZeta K) z = logDeriv g z - 1 / (z - 1) := by
      rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply]
      change logDeriv (g / (fun w : ℂ => w - 1)) z = _
      rw [logDeriv_div (g := fun w : ℂ => w - 1) z
        (FieldGrowth.right_nonzero hRH hg (by linarith)) (sub_ne_zero.mpr hne)
        (hg.entire z) hlin.differentiableAt, logDeriv_apply (fun w : ℂ => w - 1), hlin.deriv]
    rw [(splitPrime_hasSum K hz).LSeries_eq, hlog, regular]
    ring
  · intro z hz
    have hA := hg.entire.analyticAt z
    exact (hA.deriv.div hA (FieldGrowth.right_nonzero hRH hg hz)).neg.sub
      (splitCorrection_analytic K z hz)
  · intro a ha ha₁
    obtain ⟨A,hA,hlog⟩ := FieldGrowth.logDeriv_strip hRH hg growth ha ha₁
    obtain ⟨B,hB,hcorr⟩ := splitCorrection_bound K ha
    refine ⟨A + B, by positivity, fun z hl hr => ?_⟩
    have hG : 1 ≤ 1 + Real.log (1 + |z.im|) :=
      le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))
    rw [regular, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hcorr z hl).trans
      (le_mul_of_one_le_right hB hG)))
    rw [norm_neg]
    exact hlog z hl (by linarith)

def mass (K : Type) [Field K] [NumberField K] (m : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) *
    ∑ p ∈ ((Finset.range (m+1)).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K),
      Real.log p

theorem prefix_eq (K : Type) [Field K] [NumberField K] (m : ℕ) :
    rationalStrictPrefix (splitPrimeCoefficients K) ((m+1 : ℕ) : ℝ) = (mass K m : ℂ) := by
  rw [rationalStrictPrefix, Nat.ceil_natCast, mass, ofReal_mul, ofReal_natCast, ofReal_sum,
    Finset.mul_sum, Finset.filter_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => splitPrimeCoefficients_apply K p

include hRH hg growth in
theorem prefix_bound {t : ℝ} (ht : 1/2 < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |mass K m - m| ≤ C * (m : ℝ)^t := by
  obtain ⟨C,hC,hpre⟩ := strictPrefix_main_term (pole hRH hg growth) ht ht₁
  refine ⟨C * 2^t + 1, by positivity, fun m hm => ?_⟩
  have hx := hpre ((m+1 : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ m+1 by omega))
  rw [prefix_eq K m, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hx
  have ht₀ : 0 ≤ t := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hle : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m+1 ≤ 2*m by omega)
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ht₀) hC
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
  rw [abs_le] at hx ⊢
  push_cast at hx hp
  constructor <;> linarith [Real.one_le_rpow hm' ht₀]

theorem cell_eq (K : Type) [Field K] [NumberField K] (m : ℕ) :
    centeredSplitPrimeCellScore K m = (mass K (m/2) - ((m/2:ℕ):ℝ)) - (mass K m - m) := by
  let S := fun n : ℕ => ((Finset.range (n+1)).filter Nat.Prime).filter
    (rationalPrimeSplitsCompletely K)
  have hsub : S (m/2) ⊆ S m := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have he : ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K) =
      S m \ S (m/2) := by
    ext p
    simp only [S, cellIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    by_cases hp : p.Prime <;> by_cases hs : rationalPrimeSplitsCompletely K p <;>
      simp [hp, hs]
    omega
  rw [centeredSplitPrimeCellScore, he, Finset.sum_sdiff_eq_sub hsub, Nat.cast_sub (Nat.div_le_self m 2)]
  unfold mass
  dsimp [S]
  ring

include hRH hg growth in
theorem centered_bound (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |centeredSplitPrimeCellScore K m| ≤ C * (m:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hpre⟩ := prefix_bound hRH hg growth (t := 1/2+ε) (by linarith) (by linarith)
  refine ⟨C+C, by positivity, 2, fun m hm => ?_⟩
  rw [cell_eq, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hpre (m/2) (by omega)).trans ?_) (hpre m (by omega)))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.div_le_self m 2) (by positivity)) hC

end
end FieldTarget.PrimePairs.SplitPrefix

#print axioms FieldTarget.PrimePairs.SplitPrefix.pole
#print axioms FieldTarget.PrimePairs.SplitPrefix.prefix_eq
#print axioms FieldTarget.PrimePairs.SplitPrefix.prefix_bound
#print axioms FieldTarget.PrimePairs.SplitPrefix.cell_eq
#print axioms FieldTarget.PrimePairs.SplitPrefix.centered_bound
