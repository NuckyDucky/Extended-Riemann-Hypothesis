import EllipsePaint

/-!
Linear identity-coordinate sums over prime powers. The weight of each
prime and positive exponent is arbitrary and can include the logarithm.
At 23 we use the inertia-averaged identity coefficient.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows Finset

def fieldCoefficient (p k : ℕ) : ℤ :=
  if p = 23 then 3 else hits (power (byCylinder p) k) e

def signedSample (p : ℕ) : ℤ := (reps A p + sample p) / 2 - 1

theorem signedSample_eq {p : ℕ} (hp : Nat.Prime p) : signedSample p = signAt p := by
  have ht := (sample_eq (multiplier_away hp 1)).2
  rw [pow_one] at ht
  rw [signedSample,ht,signAt,mass]

theorem field_eq {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    2 * fieldCoefficient p (k+1) = 3 * corrected A p k := by
  by_cases h : p = 23
  · subst p
    norm_num [fieldCoefficient,(corrected_23 k).1]
  · rw [fieldCoefficient,ite_eq_right h,corrected_identity hp h]

theorem prime_pencil {p : ℕ} (hp : Nat.Prime p) (K : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ range (K+1), w (j+1) * fieldCoefficient p (j+1) =
    3/2 * ((∑ j ∈ range (K+1), w (j+1) * reps A ((p:ℤ)^(j+1))) -
      (signedSample p:ℝ) * ∑ j ∈ range K, w (j+2) * reps A ((p:ℤ)^j)) := by
  have hs (j : ℕ) :
      w (j+1) * fieldCoefficient p (j+1) = 3/2 * (w (j+1) * corrected A p j) := by
    have he : (2:ℝ) * fieldCoefficient p (j+1) = 3 * (corrected A p j:ℝ) := by
      exact_mod_cast field_eq hp j
    linear_combination (w (j+1)/2)*he
  simp_rw [hs]
  rw [←Finset.mul_sum,signedSample_eq hp,sum_range_succ',sum_range_succ' (fun j =>
    w (j+1) * reps A ((p:ℤ)^(j+1))),mul_sum]
  simp only [corrected,pow_one,Nat.zero_add,Int.cast_sub,Int.cast_mul]
  have hc (j : ℕ) : w (j+2) * ((reps A ((p:ℤ)^(j+2)):ℝ) -
      (signAt p:ℝ) * reps A ((p:ℤ)^j)) =
      w (j+2) * reps A ((p:ℤ)^(j+2)) - (signAt p:ℝ) * (w (j+2) * reps A ((p:ℤ)^j)) := by ring
  simp_rw [hc]
  rw [sum_sub_distrib]
  ring

theorem prime_window (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (K : ℕ → ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ p ∈ s, ∑ j ∈ range (K p+1), w p (j+1) * fieldCoefficient p (j+1)) =
    3/2 * ∑ p ∈ s, ((∑ j ∈ range (K p+1), w p (j+1) * reps A ((p:ℤ)^(j+1))) -
      (signedSample p:ℝ) * ∑ j ∈ range (K p), w p (j+2) * reps A ((p:ℤ)^j)) := by
  rw [mul_sum]
  exact sum_congr rfl fun p hp => prime_pencil (hs p hp) (K p) (w p)

#print axioms signedSample_eq
#print axioms field_eq
#print axioms prime_pencil
#print axioms prime_window
end FieldTarget.CylinderThesis.Ellipse
