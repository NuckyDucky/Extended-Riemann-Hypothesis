import ActualGao31

/-! The complete rational singleton generating function at the actual
mass and signed rows. No sign hypothesis or lower bound on the cutoff. -/
noncomputable section
namespace E31.Fold
open FieldTarget.CylinderThesis.Ellipse.Product GaoRational31
open Scott.EllipseLog (weighted)
open scoped Classical

abbrev AF := ArithmeticFunction ℝ

def mu (c : Bool) (z : ℕ) (x : ℝ) : AF :=
  ⟨fun n => x ^ count z n * invCoeff c n, by simp⟩

theorem mu_at (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    mu c z x n = x ^ count z n * invCoeff c n := rfl

theorem mu_one (c : Bool) (z : ℕ) : mu c z 1 = invCoeff c := by
  ext n
  rw [mu_at,one_pow,one_mul]

theorem mu_neg (z : ℕ) : mu true z (-1) = ActualGao31.flipped z := by
  ext n
  rw [mu_at,ActualGao31.flipped_at]

theorem count_sum (z n : ℕ) :
    count z n = n.factorization.sum (fun p e => if z < p ∧ e = 1 then 1 else 0) := by
  simp [count,Finsupp.sum]

theorem count_mul (z : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    count z (a*b) = count z a + count z b := by
  rw [count_sum,count_sum,count_sum,Nat.factorization_mul_of_coprime h,
      Finsupp.sum_add_index_of_disjoint]
  exact h.disjoint_primeFactors

theorem count_power (z : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    count z (p^e) = if z < p ∧ e = 1 then 1 else 0 := by
  rw [count_sum,hp.factorization_pow,Finsupp.sum_single_index]
  simp

theorem mu_mult (c : Bool) (z : ℕ) (x : ℝ) : (mu c z x).IsMultiplicative := by
  constructor
  · simp [mu_at,count,(inv_multiplicative c).map_one]
  · intro a b h
    rw [mu_at,mu_at,mu_at,count_mul z h,pow_add,(inv_multiplicative c).map_mul_of_coprime h]
    ring

def folded (c : Bool) (z : ℕ) (x : ℝ) : AF := mu c z x * coeff c

theorem folded_mult (c : Bool) (z : ℕ) (x : ℝ) :
    (folded c z x).IsMultiplicative :=
  (mu_mult c z x).mul (multiplicative c)

theorem actual_inverse (c : Bool) : invCoeff c * coeff c = 1 := by
  cases c
  · exact inverse false
  · exact EllipseInverse30.signed_inverse.1

/-- At a positive power only the singleton divisor differs from the inverse. -/
theorem difference (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) (g : AF) :
    (mu c z x * g) (p^e) - (invCoeff c * g) (p^e) =
      if z < p then (1-x) * (coeff c p * g (p^(e-1))) else 0 := by
  rw [eval_pow hp,eval_pow hp,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [mu_at,count_power z hp,inv_power c hp]
    by_cases h : z < p
    · simp [h,localInv]
      ring
    · simp [h,localInv]
  · intro k _ hk
    simp [mu_at,count_power z hp,hk]

theorem prime_power (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) :
    folded c z x (p^e) =
      if z < p then (1-x) * (coeff c p * coeff c (p^(e-1))) else 0 := by
  have h := difference c z x hp he (coeff c)
  rw [actual_inverse,ArithmeticFunction.one_apply_ne (one_lt_pow₀ hp.one_lt he.ne').ne',
    sub_zero] at h
  exact h

def R (c : Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, coeff c p * coeff c (p^(n.factorization p - 1))

def Rough (z n : ℕ) : Prop := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, z < p

theorem all_powers (c : Bool) (z : ℕ) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    folded c z x n =
      ∏ p ∈ n.primeFactors, if z < p then
        (1-x) * (coeff c p * coeff c (p^(n.factorization p - 1))) else 0 := by
  rw [(folded_mult c z x).multiplicative_factorization _ hn]
  refine Finset.prod_congr n.support_factorization fun p h => ?_
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact prime_power c z x hp (hp.factorization_pos_of_dvd hn hd)

theorem formula (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    folded c z x n =
      if Rough z n then (1-x)^n.primeFactors.card * R c n else 0 := by
  by_cases hn : n = 0
  · simp [hn,Rough]
  rw [all_powers c z x hn]
  by_cases h : Rough z n
  · rw [ite_eq_left h,R,← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => ite_eq_left (h.2 p hp)
  rw [ite_eq_right h]
  have h' : ¬∀ p ∈ n.primeFactors, z < p := fun hg => h ⟨hn,hg⟩
  push Not at h'
  obtain ⟨p,hp,hz⟩ := h'
  exact Finset.prod_eq_zero hp (ite_eq_right (not_lt.mpr hz))

def logA (c : Bool) : AF :=
  ⟨fun n => coeff c n * Real.log n,by simp⟩

def Lambda (c : Bool) : AF := invCoeff c * logA c

theorem log_conv (u : AF) (c : Bool) (n : ℕ) :
    (u * logA c) n = weighted u (coeff c) n := by
  rw [ArithmeticFunction.mul_apply,weighted]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Lambda_at (c : Bool) (n : ℕ) :
    Lambda c n = weighted (invCoeff c) (coeff c) n := log_conv _ _ _

theorem Lambda_power (c : Bool) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Lambda c (p^e) = ∑ i ∈ Finset.range (e+1), localInv c p i * coeff c (p^(e-i)) *
      (((e-i : ℕ) : ℝ) * Real.log p) := by
  rw [Lambda_at,EllipseInverse30.weighted_power c hp]

theorem log_fold (u : AF) (c : Bool) : u * logA c = (u * coeff c) * Lambda c := by
  rw [Lambda,← mul_assoc, mul_assoc u (coeff c),mul_comm (coeff c) (invCoeff c),
    actual_inverse,mul_one]

theorem log_formula (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    weighted (mu c z x) (coeff c) n =
      ∑ d ∈ n.divisors,
        (if Rough z d then (1-x)^d.primeFactors.card * R c d else 0) * Lambda c (n/d) := by
  rw [← log_conv,log_fold]
  change (folded c z x * Lambda c) n = _
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => folded c z x a * Lambda c b)]
  exact Finset.sum_congr rfl fun d _ => by rw [formula]

theorem weighted_power (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) :
    weighted (mu c z x) (coeff c) (p^e) = Lambda c (p^e) +
      (if z < p then (1-x) * (coeff c p *
        (coeff c (p^(e-1)) * Real.log (↑(p^(e-1) : ℕ) : ℝ))) else 0) := by
  rw [← log_conv,add_comm]
  exact sub_eq_iff_eq_add.mp (difference c z x hp he (logA c))

def twiceEven (c : Bool) (z : ℕ) : AF :=
  mu c z 1 + mu c z (-1) - (mu c z 0 + mu c z 0)

theorem twiceEven_at (c : Bool) (z n : ℕ) :
    twiceEven c z n = if Even (count z n) ∧ 0 < count z n then
       2 * invCoeff c n else 0 := by
  change mu c z 1 n + mu c z (-1) n - (mu c z 0 n + mu c z 0 n) = _
  simp only [mu_at,one_pow,one_mul,neg_one_pow_eq_ite]
  by_cases h : count z n = 0
  · simp [h]
  by_cases h' : Even (count z n) <;>
    simp [h',Nat.pos_of_ne_zero h,zero_pow h,two_mul]

def block (c : Bool) (z n : ℕ) : ℝ :=
  if Rough z n ∧ 0 < n.primeFactors.card then
    ((2 : ℝ)^n.primeFactors.card - 2) * R c n else 0

theorem block_at (c : Bool) (z n : ℕ) :
    (twiceEven c z * coeff c) n = block c z n := by
  rw [twiceEven,sub_mul,add_mul,add_mul]
  change folded c z 1 n + folded c z (-1) n - (folded c z 0 n + folded c z 0 n) = _
  rw [formula,formula,formula,block]
  by_cases hr : Rough z n
  · by_cases h : n.primeFactors.card = 0
    · simp [hr,h]
    · simp [hr,Nat.pos_of_ne_zero h,zero_pow h,show (1:ℝ) - -1 = 2 by norm_num]
      ring
  · simp [hr]

theorem block_prime_power (c : Bool) (z : ℕ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) : block c z (p^e) = 0 := by
  simp [block,Nat.primeFactors_prime_pow he.ne' hp]

theorem block_log (c : Bool) (z n : ℕ) :
    weighted (twiceEven c z) (coeff c) n =
      ∑ d ∈ n.divisors, block c z d * Lambda c (n/d) := by
  rw [← log_conv,log_fold,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => (twiceEven c z * coeff c) a * Lambda c b)]
  exact Finset.sum_congr rfl fun d _ => by rw [block_at]

end E31.Fold

#print axioms E31.Fold.mu_at
#print axioms E31.Fold.mu_one
#print axioms E31.Fold.mu_neg
#print axioms E31.Fold.count_sum
#print axioms E31.Fold.count_mul
#print axioms E31.Fold.count_power
#print axioms E31.Fold.mu_mult
#print axioms E31.Fold.folded_mult
#print axioms E31.Fold.actual_inverse
#print axioms E31.Fold.difference
#print axioms E31.Fold.prime_power
#print axioms E31.Fold.all_powers
#print axioms E31.Fold.formula
#print axioms E31.Fold.log_conv
#print axioms E31.Fold.Lambda_at
#print axioms E31.Fold.Lambda_power
#print axioms E31.Fold.log_fold
#print axioms E31.Fold.log_formula
#print axioms E31.Fold.weighted_power
#print axioms E31.Fold.twiceEven_at
#print axioms E31.Fold.block_at
#print axioms E31.Fold.block_prime_power
#print axioms E31.Fold.block_log
