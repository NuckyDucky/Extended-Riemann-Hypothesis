import Discriminant23Gaussian
import GaussianAbsMass
import RationalPrimePowers

/-! Keep the actual signed prime coefficients, including 23, and bound
all remaining powers by their absolutely convergent Dirichlet mass. -/
namespace FieldTarget
open Complex ERH.ExternalResearch MeasureTheory Set
open scoped Classical
noncomputable section

def gaussianPrimeCoeff (n : ℕ) : ℝ :=
  if n.Prime then fullHeatCoeff n else 0

def gaussianHigherCoeff (n : ℕ) : ℝ :=
  if n.Prime then 0 else fullHeatCoeff n

theorem fullHeatCoeff_support (n : ℕ) (hn : ¬IsPrimePow n) :
    fullHeatCoeff n = 0 := by
  simp [fullHeatCoeff,discriminant23_fullLogDerivCoeff_of_not_primePower hn]

theorem fullHeatCoeff_log_bound (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    ‖(fullHeatCoeff (p^k):ℂ)‖ ≤ 2*Real.log p := by
  rw [fullHeatCoeff_complex]
  have hPow : IsPrimePow (p^k) := (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  have hLog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  by_cases h23 : p = 23
  · subst p
    have hMin : (23^k:ℕ).minFac = 23 := hp.pow_minFac hk.ne'
    have hu : discriminant23UnramifiedLogDerivCoeff (23^k) = 0 := by
      simp [discriminant23UnramifiedLogDerivCoeff,hPow,hMin]
    have hr : discriminant23RamifiedLogDerivCoeff (23^k) = -(Real.log 23:ℂ) := by
      simp [discriminant23RamifiedLogDerivCoeff,hPow,hMin]
    rw [discriminant23FullLogDerivCoeff,hu,hr,zero_add,norm_neg,
      Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 23)]
  · have hMin : (p^k).minFac ≠ 23 := (hp.pow_minFac hk.ne').trans_ne h23
    have hr : discriminant23RamifiedLogDerivCoeff (p^k) = 0 := by
      simp [discriminant23RamifiedLogDerivCoeff,hMin]
    rw [discriminant23FullLogDerivCoeff,hr,add_zero]
    exact discriminant23_unramifiedLogDerivCoeff_bound p hp k hk

theorem gaussian_coeff_split (n : ℕ) :
    fullHeatCoeff n = gaussianPrimeCoeff n + gaussianHigherCoeff n := by
  by_cases hp : n.Prime <;> simp [gaussianPrimeCoeff,gaussianHigherCoeff,hp]

theorem gaussian_prime_complex_eq :
    (fun n => (gaussianPrimeCoeff n:ℂ)) =
      RationalPrimePowers.primeCoefficients (fun n => (fullHeatCoeff n:ℂ)) := by
  funext n
  by_cases hp : n.Prime <;> simp [gaussianPrimeCoeff,RationalPrimePowers.primeCoefficients,hp]

theorem gaussian_higher_complex_eq :
    (fun n => (gaussianHigherCoeff n:ℂ)) =
      RationalPrimePowers.higherCoefficients (fun n => (fullHeatCoeff n:ℂ)) := by
  funext n
  by_cases hp : n.Prime
  · simp [gaussianHigherCoeff,RationalPrimePowers.higherCoefficients,RationalPrimePowers.higherSupport,hp]
  · by_cases hn : IsPrimePow n
    · simp [gaussianHigherCoeff,RationalPrimePowers.higherCoefficients,RationalPrimePowers.higherSupport,hp,hn]
    · simp [gaussianHigherCoeff,RationalPrimePowers.higherCoefficients,RationalPrimePowers.higherSupport,
        hp,hn,fullHeatCoeff_support n hn]

theorem gaussian_higher_summable {s : ℂ} (hs : 1/2 < s.re) :
    LSeriesSummable (fun n => (gaussianHigherCoeff n:ℂ)) s := by
  rw [gaussian_higher_complex_eq]
  exact RationalPrimePowers.correction_summable (by norm_num : (0:ℝ) ≤ 2)
    (fun p hp k hk => fullHeatCoeff_log_bound p hp k (by omega)) hs

theorem gaussian_prime_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (gaussianPrimeCoeff n:ℂ)) s
      (logDeriv discriminant23ClassFactor s -
        RationalPrimePowers.correction (fun n => (fullHeatCoeff n:ℂ)) s) := by
  rw [gaussian_prime_complex_eq]
  exact RationalPrimePowers.prime_hasSum_sub_correction (by norm_num : (0:ℝ) ≤ 2)
    (fun p hp k hk => fullHeatCoeff_log_bound p hp k (by omega))
    (fun n hn => by simp [fullHeatCoeff_support n hn])
    (by linarith) (fullHeatCoeff_hasSum hs)

theorem gaussian_prime_correction_analytic :
    AnalyticOnNhd ℂ (RationalPrimePowers.correction (fun n => (fullHeatCoeff n:ℂ)))
      {s : ℂ | 1/2 < s.re} :=
  RationalPrimePowers.correction_analyticOnNhd (by norm_num : (0:ℝ) ≤ 2)
    (fun p hp k hk => fullHeatCoeff_log_bound p hp k (by omega))

theorem fullGaussian_split (u : ℝ) :
    logGaussian fullHeatCoeff u =
      logGaussian gaussianPrimeCoeff u + logGaussian gaussianHigherCoeff u := by
  have hEq : fullHeatCoeff = fun n => gaussianPrimeCoeff n+gaussianHigherCoeff n :=
    funext gaussian_coeff_split
  rw [hEq]
  exact logGaussian_add_of_lseries (gaussian_prime_hasSum (by norm_num : 1 < (2:ℂ).re)).LSeriesSummable
    (gaussian_higher_summable (by norm_num : 1/2 < (2:ℂ).re))

/-- The entire collection of nonprime powers costs only an arbitrarily small
exponential after normalization. No cancellation estimate is assumed. -/
theorem gaussian_higher_subexponential (ε : ℝ) (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ), |logGaussian gaussianHigherCoeff u| ≤ C*Real.exp (ε*u) := by
  let θ : ℝ := 1/2 + min ε 1
  have hm : 0 < min ε (1:ℝ) := lt_min hε zero_lt_one
  have hθ : 1/2 < θ := by dsimp [θ]; linarith
  have hθ' : θ ≤ 2 := by dsimp [θ]; linarith [min_le_right ε (1:ℝ)]
  let C := gaussianLSeriesMass (fun n => (gaussianHigherCoeff n:ℂ)) θ
  have hC : 0 ≤ C := gaussianLSeriesMass_nonneg _ _
  refine ⟨C,hC,fun u hu => ?_⟩
  have hb : LSeriesSummable (fun n => (gaussianHigherCoeff n:ℂ)) (θ:ℂ) :=
    gaussian_higher_summable (by simpa using hθ)
  have hrate : (θ-1/2)*u ≤ ε*u := by
    apply mul_le_mul_of_nonneg_right _ hu
    dsimp only [θ]
    linarith [min_le_left ε (1:ℝ)]
  exact (logGaussian_absMass (by linarith : 0 ≤ θ) hθ' hb u).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hC)

/-- The actual prime-only reading has the same logarithmic derivative poles,
with the analytic higher-power correction explicitly subtracted. -/
theorem primeGaussian_poleData :
    Deduction.PoleData (logGaussian gaussianPrimeCoeff)
      (fun z => GaussianLandau.gaussianTransform gaussianPrimeCoeff discriminant23ClassFactor
        (RationalPrimePowers.correction (fun n => (fullHeatCoeff n:ℂ))) (z+((1/2:ℝ):ℂ)))
      (DyadicPrimeWindow.shiftedZeros discriminant23ClassFactor (1/2)) := by
  apply GaussianLandau.gaussian_poleData_of_hasSum (B := 2)
  · norm_num
  · intro n
    by_cases hp : n.Prime
    · simpa [gaussianPrimeCoeff,hp] using fullHeatCoeff_bound n
    · simp [gaussianPrimeCoeff,hp]
  · exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  · exact gaussian_prime_correction_analytic
  · refine ⟨2,by norm_num,?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1=1 ∨ 1=2) (by norm_num)).1
  · intro s hs
    exact gaussian_prime_hasSum hs

end
end FieldTarget

#print axioms FieldTarget.fullHeatCoeff_support
#print axioms FieldTarget.fullHeatCoeff_log_bound
#print axioms FieldTarget.gaussian_coeff_split
#print axioms FieldTarget.gaussian_prime_complex_eq
#print axioms FieldTarget.gaussian_higher_complex_eq
#print axioms FieldTarget.gaussian_higher_summable
#print axioms FieldTarget.gaussian_prime_hasSum
#print axioms FieldTarget.gaussian_prime_correction_analytic
#print axioms FieldTarget.fullGaussian_split
#print axioms FieldTarget.gaussian_higher_subexponential
#print axioms FieldTarget.primeGaussian_poleData
