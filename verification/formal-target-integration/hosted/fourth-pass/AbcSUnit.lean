import FormalTargets.AbcInequalityRelative

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Module IsDedekindDomain
open AbcInequalityRelative
open AbcStatement Arithmetic.ConstantSlope
namespace FourthPassHosted

private theorem logNorm_nonneg {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have hn : 1 ≤ Ideal.absNorm v.asIdeal :=
    Nat.one_le_iff_ne_zero.mpr (fun hz => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz))
  exact_mod_cast hn

/-- An x and x-1 unit condition outside S localizes the exact ABC radical
to a finite ideal-norm sum. -/
theorem radical_le_S {K : Type} [Field K] [NumberField K] (x : K)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hunit : ∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (x-1) = 1) :
    logarithmicRadical x ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K := by
  classical
  let T := S.filter (fun v => v.valuation K x ≠ 1 ∨ v.valuation K (x-1) ≠ 1)
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
      (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x-1) ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro v _
    simp only [T, Finset.mem_filter]
    constructor
    · intro hv
      refine ⟨?_, hv⟩
      by_contra hnot
      obtain ⟨hx,hx1⟩ := hunit v hnot
      exact hv.elim (fun h => h hx) (fun h => h hx1)
    · exact And.right
  unfold logarithmicRadical
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => logNorm_nonneg v)

/-- The exact slope-one clause therefore bounds the S-unit equation
x + (1-x) = 1; this is not a general curve transport. -/
theorem abc_slopeOne_SUnit (h : AllDegrees) (t : ℕ)
    (K : Type) [Field K] [NumberField K] (x : K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hunit : ∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (x-1) = 1) :
    absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) *
      ((∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K) +
      (2 ^ (2 ^ 13 * (t + 2)) : ℕ) * (Real.log |(discr K : ℝ)| / finrank ℚ K) +
      (2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) * (1 + Real.log (finrank ℚ K)) ^ (2 ^ (2 ^ 13 * (t + 2)) : ℕ) := by
  have hb := h.2 t K x hx hx1
  have hr := radical_le_S x S hunit
  have hs : 0 ≤ 1 + 1 / ((t : ℝ) + 1) := by positivity
  have hm := mul_le_mul_of_nonneg_left hr hs
  exact hb.trans (add_le_add_right (add_le_add_right hm _) _)

#print axioms radical_le_S
#print axioms abc_slopeOne_SUnit
end FourthPassHosted
