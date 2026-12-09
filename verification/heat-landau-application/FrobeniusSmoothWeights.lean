import FrobeniusWeightedBlocks

namespace ERH.ExternalResearch
noncomputable section

def primeExpWeight (p t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(p^k*t))

def primeHeatWeight (p t : ℝ) (k : ℕ) : ℝ :=
  primeExpWeight p t k - primeExpWeight p (2*t) k

def primeGaussianWeight (p t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-Real.pi * (p^k*t)^2)

theorem primeExpWeight_antitone {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    Antitone (primeExpWeight p t) := by
  intro a b hab
  unfold primeExpWeight
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hab) ht

theorem primeGaussianWeight_antitone {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    Antitone (primeGaussianWeight p t) := by
  intro a b hab
  unfold primeGaussianWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hab) ht
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp0 _) ht) hle 2

theorem gaussian_threeCycle_bounds {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (N : ℕ) :
    0 ≤ signedReturnSum (primeGaussianWeight p t) N ∧
      signedReturnSum (primeGaussianWeight p t) N ≤
        2*(primeGaussianWeight p t 1-primeGaussianWeight p t (3*N+1)) :=
  signedReturnSum_antitone (primeGaussianWeight_antitone hp ht) N

theorem heat_threeCycle_bounds {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (N : ℕ) :
    -(2*(primeExpWeight p (2*t) 1-primeExpWeight p (2*t) (3*N+1))) ≤
        signedReturnSum (primeHeatWeight p t) N ∧
      signedReturnSum (primeHeatWeight p t) N ≤
        2*(primeExpWeight p t 1-primeExpWeight p t (3*N+1)) :=
  signedReturnSum_difference (primeExpWeight_antitone hp ht)
    (primeExpWeight_antitone hp (by positivity)) N

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.primeExpWeight_antitone
#print axioms ERH.ExternalResearch.primeGaussianWeight_antitone
#print axioms ERH.ExternalResearch.gaussian_threeCycle_bounds
#print axioms ERH.ExternalResearch.heat_threeCycle_bounds
