import SexticTraceAverage
import DedekindCenteredPrimeArea
import DedekindRelativePrimePrefix

/-! The preceding trace average and the earlier factorial gcd ask for the
same cofinal estimate. The common sextic conclusion needs only modulus 23. -/

namespace SuperZetaResearch.LiuComparison

open ArtinPrimitiveRootsConjecture FieldTarget NumberField Set
open SuperZetaResearch.Discriminant23SplitMass

noncomputable section

/-- The premise of the original cubic gcd theorem, with its integer cutoff power. -/
def CofinalFactorialGcdUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1+δ)*U),
      let x := Real.exp u
      Real.log (cubicCutoffModulus x) - Real.log (cubicCutoffGcdIndex x) ≤
        (⌊x/2⌋₊ : ℝ) * (C * Real.exp ((1/2+ε)*u))

-- Check that the archived theorem accepts this exact gcd premise.
example (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    StripZerosOnLine χ.LFunction) :
    CofinalFactorialGcdUpper → DedekindZetaRH Discriminant23GaloisField :=
  discriminant23RH_of_cubic_gcd_bound hD

private theorem late_cutoff {u : ℝ} (hu : Real.log 2 ≤ u) :
    2 ≤ Real.exp u ∧ 0 < (⌊Real.exp u/2⌋₊ : ℝ) := by
  have hx : 2 ≤ Real.exp u := (Real.log_le_iff_le_exp (by norm_num)).mp hu
  exact ⟨hx, by exact_mod_cast (Nat.floor_pos.mpr (by linarith : 1 ≤ Real.exp u/2))⟩

private theorem rounding_allowance {ε u : ℝ} (hε : 0 < ε) (hu : Real.log 2 ≤ u) :
    Real.log (2 * Real.exp u) ≤ 2 * Real.exp ((1/2+ε)*u) := by
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos u).ne',Real.log_exp]
  have hu0 : 0 ≤ u := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hu
  nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.add_one_le_exp ((1/2+ε)*u), mul_nonneg hε.le hu0]

theorem cofinalFactorialGcd_iff_contour {c : ℝ} (hc : 1 < c) :
    CofinalFactorialGcdUpper ↔ CofinalClassContourBound c := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,C,hC,hW⟩ := h ε hε
    refine ⟨δ,hδ,C+60,by positivity,fun U₀ => ?_⟩
    obtain ⟨U,hU,hall⟩ := hW (max U₀ (Real.log 2))
    refine ⟨U,(le_max_left _ _).trans hU,fun u hu => ?_⟩
    have hu2 := (le_max_right _ _).trans (hU.trans hu.1)
    obtain ⟨hx,hb⟩ := late_cutoff hu2
    have hG := (div_le_iff₀ hb).mpr (by simpa only [mul_comm (⌊Real.exp u/2⌋₊ : ℝ)] using hall u hu)
    have hR := (ratio_contour_error hc hx).1
    rw [add_mul]
    linarith only [hG,hR,rounding_allowance hε hu2]
  · intro h ε hε
    obtain ⟨δ,hδ,C,hC,hW⟩ := h ε hε
    refine ⟨δ,hδ,C+40,by positivity,fun U₀ => ?_⟩
    obtain ⟨U,hU,hall⟩ := hW (max U₀ (Real.log 2))
    refine ⟨U,(le_max_left _ _).trans hU,fun u hu => ?_⟩
    have hu2 := (le_max_right _ _).trans (hU.trans hu.1)
    obtain ⟨hx,hb⟩ := late_cutoff hu2
    dsimp only
    rw [mul_comm (⌊Real.exp u/2⌋₊ : ℝ)]
    apply (div_le_iff₀ hb).mp
    have hR := (ratio_contour_error hc hx).2
    rw [add_mul]
    linarith only [hall u hu,hR,rounding_allowance hε hu2]

theorem cofinalFactorialGcd_iff_traceAverage :
    CofinalFactorialGcdUpper ↔ CofinalTraceAverageUpper :=
  (cofinalFactorialGcd_iff_contour (c := 2) (by norm_num)).trans
    ((cofinalClassContourBound_iff_completeSplitMassLower (c := 2) (by norm_num)).trans
      cofinalTraceAverage_iff_completeSplitMass.symm)

theorem sexticRH_of_mod23_and_factorialGcd
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hGcd : CofinalFactorialGcdUpper) :
    DedekindZetaRH Discriminant23GaloisField :=
  sexticRH_of_mod23_and_traceAverage hD (cofinalFactorialGcd_iff_traceAverage.mp hGcd)

#print axioms cofinalFactorialGcd_iff_contour
#print axioms cofinalFactorialGcd_iff_traceAverage
#print axioms sexticRH_of_mod23_and_factorialGcd

#check @sexticRH_of_mod23_and_traceAverage
#check @sexticRH_of_mod23_and_factorialGcd
#check @dedekindZetaRH_of_galois_centeredSplitPrimeAreas
#check @dedekindZetaRH_of_dirichlet_and_nonabelian_good_prime_prefix_upper_bounds
#print axioms dedekindZetaRH_of_galois_centeredSplitPrimeAreas
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_good_prime_prefix_upper_bounds

end
end SuperZetaResearch.LiuComparison
