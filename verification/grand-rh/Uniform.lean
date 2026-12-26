import Mathlib

/- Algebraic saving for the tilted compact measure at an arbitrary larger stage.
   v = 1/2 - x, u = Re sqrt(M² - 1/4 + (λ - 1/2)²).
   Inputs are the kernel identity and exclusion of a smaller ellipse. -/
noncomputable section
namespace DeltaUniform

theorem paid (M N v g u : ℝ) (hm : 1 ≤ M) (hn : 0 ≤ N) (hs : N ≤ M)
    (hv : 0 < v) (vk : v ≤ 1/2) (hu : 2*M*v ≤ u)
    (root : (u^2-v^2)*(u^2+g^2) = (M^2-1/4)*u^2)
    (small : N^2*(1-4*v^2) ≤ g^2) :
    M^2 - u^2 ≥ N^2*(1-4*v^2) := by
  have hp : 0 < M := by linarith
  have pu : 0 < u := lt_of_lt_of_le (by positivity) hu
  have w : u^2 ≥ (2*M*v)^2 := by gcongr
  have vm : v < u := by nlinarith
  have a : v^2 ≤ u^2 := by nlinarith
  have num : 0 ≤ (u^2-v^2)*(g^2-N^2*(1-4*v^2)) :=
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr small)
  have w2 : 4*N^2*v^2 ≤ u^2 := by
    have y : N^2 ≤ M^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right y (sq_nonneg v)]
  have f : 0 ≤ (u^2-4*N^2*v^2)*(1-4*v^2) :=
    mul_nonneg (sub_nonneg.mpr w2) (by nlinarith)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pu)
  linarith only [root,num,f]

theorem saving (M N v u : ℝ) (hm : 1 ≤ M) (hn : 0 ≤ N) (hs : N ≤ M)
    (hv : 0 < v) (hi : v ≤ 1/2)
    (paid : M^2-u^2 ≥ N^2*(1-4*v^2)) :
    N^2/(4*M^2) ≤ 1/2 - (u/(2*M) - v) := by
  have d : M^2 - u^2 ≤ 2*M*(M-u) := by nlinarith [sq_nonneg (M-u)]
  have ne : 0 < M := by linarith
  have a : N^2 ≤ M^2 := by nlinarith
  have b : v^2 ≤ v := by nlinarith
  have k : N^2*v^2 ≤ M^2*v := mul_le_mul a b (sq_nonneg v) (sq_nonneg M)
  field_simp
  nlinarith

theorem time (U M q x : ℝ) :
    U*q + (M-2*M*(q-x+1/2))*Real.log U =
      (U-2*M*Real.log U)*q + 2*M*x*Real.log U := by ring

#print axioms paid
#print axioms saving
#print axioms time
end DeltaUniform
