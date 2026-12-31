import Fold31
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Jointly weighted mass and signed reads, filtered by actual prime powers.
The weight depends on the whole norm. -/
noncomputable section
namespace E31.Fold
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open Scott.EllipseLog (weighted)
open S3Windows
open scoped Classical

theorem off_power (c : Bool) (n : ℕ) (h : ¬IsPrimePow n) : Lambda c n = 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [Lambda_at,weighted]
  | prime_pow p e hp he =>
    exact (h ((isPrimePow_nat_iff _).2 ⟨p,e,hp,he,rfl⟩)).elim
  | coprime a b ha hb hab _ _ =>
    rw [Lambda_at]
    exact Scott.EllipseLog.composite_zero (inv_multiplicative c)
      (multiplicative c) (actual_inverse c) ha hb hab

def primes (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => IsPrimePow (n/d)

theorem read (u : AF) (c : Bool) (n : ℕ) :
    weighted u (coeff c) n =
      ∑ d ∈ primes n, (u * coeff c) d * Lambda c (n/d) := by
  rw [← log_conv,log_fold,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => (u * coeff c) a * Lambda c b)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd h
  have h' : ¬IsPrimePow (n/d) := fun h₁ => h (Finset.mem_filter.mpr ⟨hd,h₁⟩)
  rw [off_power _ _ h',mul_zero]

def total (S : Finset ℕ) (w : ℕ → ℝ) (u v : AF) : ℝ :=
  ∑ n ∈ S, w n * (weighted u (coeff false) n - weighted v (coeff true) n)

theorem together (S : Finset ℕ) (w : ℕ → ℝ) (u v : AF) :
    total S w u v = ∑ n ∈ S, w n * ∑ d ∈ primes n,
      ((u * coeff false) d * Lambda false (n/d) -
        (v * coeff true) d * Lambda true (n/d)) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [read u,read v,Finset.sum_sub_distrib]

def atNorm (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if Rough z n then (1-x)^n.primeFactors.card * R c n else 0

theorem generator (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) (x : ℝ) :
    total S w (mu false z x) (mu true z x) = ∑ n ∈ S, w n * ∑ d ∈ primes n,
       (atNorm false z x d * Lambda false (n/d) -
        atNorm true z x d * Lambda true (n/d)) := by
  rw [together]
  refine Finset.sum_congr rfl fun n _ => congrArg (w n * ·) ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  change folded false z x d * _ - folded true z x d * _ = _
  rw [formula,formula]
  rfl

theorem even_total (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    total S w (twiceEven false z) (twiceEven true z) =
      ∑ n ∈ S, w n * ∑ d ∈ primes n,
       (block false z d * Lambda false (n/d) -
        block true z d * Lambda true (n/d)) := by
  rw [together]
  simp only [block_at]

theorem contrast {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Lambda false (p^(k+1)) - Lambda true (p^(k+1)) =
      if coeff true p = -1 ∧ ¬3 ∣ k+1 then 3 * Real.log p else 0 := by
  rw [Lambda_at,Lambda_at]
  by_cases h : p = 23
  · subst p
    have h23 : coeff true 23 = 1 := by simpa using at_ramified true 1
    rw [EllipseInverse30.at_23,EllipseInverse30.at_23,h23]
    norm_num
  obtain ⟨g,hg⟩ := regular hp h
  rw [EllipseInverse30.mass_log hp hg,EllipseInverse30.regular_log hp hg,
    (first_regular hp hg).2]
  have hs : paint g = -2 ∨ paint g = 0 ∨ paint g = 1 := by
    have ht : ∀ x : G, paint x = -2 ∨ paint x = 0 ∨ paint x = 1 := by
      simp only [G,Prod.forall]
      decide
    exact ht g
  have he : paint e = -2 := by decide
  have he' : parity e = 1 := by decide
  have hm : paint (true,0) = 0 := by decide
  have hm' : parity (true,0) = -1 := by decide
  have ht : paint (false,1) = 1 := by decide
  have ht' : parity (false,1) = 1 := by decide
  rcases hs with h₀ | h₀ | h₀
  · norm_num [baseAt,h₀,he,he']
  · by_cases h₂ : 2 ∣ k+1 <;>
      norm_num [baseAt,h₀,mirrorAt,h₂,he,he',hm,hm']
  · by_cases h₃ : 3 ∣ k+1 <;>
      norm_num [baseAt,h₀,turnAt,h₃,he,he',ht,ht'] <;> ring

def turnPower (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p^(k+1) ∧ coeff true p = -1 ∧ ¬3 ∣ k+1

theorem turn_read (n : ℕ) :
    Lambda false n - Lambda true n =
      if turnPower n then 3 * Real.log n.minFac else 0 := by
  by_cases ht : turnPower n
  · rw [ite_eq_left ht]
    obtain ⟨p,k,hp,rfl,hp',hk⟩ := ht
    rw [contrast hp,ite_eq_left ⟨hp',hk⟩,hp.pow_minFac (by omega)]
  rw [ite_eq_right ht]
  by_cases h : IsPrimePow n
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).1 h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [contrast hp,ite_eq_right (fun hg => ht ⟨p,k,hp,rfl,hg⟩)]
  rw [off_power false n h,off_power true n h,sub_zero]

theorem prime_test (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    total S w (mu false z 1) (mu true z 1) =
      ∑ n ∈ S with turnPower n, w n * (3 * Real.log n.minFac) := by
  rw [mu_one,mu_one,total,Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Lambda_at,← Lambda_at,turn_read]
  split_ifs <;> simp

end E31.Fold

#print axioms E31.Fold.off_power
#print axioms E31.Fold.read
#print axioms E31.Fold.together
#print axioms E31.Fold.generator
#print axioms E31.Fold.even_total
#print axioms E31.Fold.contrast
#print axioms E31.Fold.turn_read
#print axioms E31.Fold.prime_test
