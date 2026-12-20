import HelixMoment

/-! A recurrence at each prime power. An additional prime multiplies the
old reading by at least two and contributes an error of absolute value at most one. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {m p N : ℕ}

theorem core_step (hp : p.Prime) (hm : 0 < m) (k : ℕ) :
    coreMoment m (p^(k+1)) = (p:ℤ)^m * coreMoment m (p^k) + chi (p^(k+1))^m := by
  rw [core_expand hm,core_expand hm,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp,sum_range_succ,Finset.mul_sum]
  rw [Nat.div_self (pow_pos hp.pos _),Nat.cast_one,one_pow,mul_one]
  apply congrArg (· + chi (p^(k+1))^m)
  apply sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : p ^ (k+1) / p ^ i = p * (p^k / p^i) := by
    rw [pow_succ',Nat.mul_div_assoc _ (pow_dvd_pow p hle)]
  rw [he,Nat.cast_mul,mul_pow]
  ring

theorem charge_bound (n m : ℕ) : -1 ≤ chi n ^ m := by
  unfold chi
  split_ifs
  · exact le_trans (by decide : (-1:ℤ) ≤ 0) (by positivity)
  · simp
  · rcases Nat.even_or_odd m with h | h
    · rw [h.neg_pow,one_pow];decide
    · rw [h.neg_pow,one_pow]

theorem core_prime_pos (hp : p.Prime) (hm : 0 < m) (k : ℕ) :
    1 ≤ coreMoment m (p^k) := by
  induction k with
  | zero => rw [pow_zero,(core_mult m).map_one]
  | succ k ih =>
    rw [core_step hp hm]
    have hn : (2:ℤ) ≤ (p:ℤ)^m := by
      exact_mod_cast show 2 ≤ p^m from one_lt_pow₀ hp.one_lt hm.ne'
    have he := charge_bound (p^(k+1)) m
    have ht := mul_le_mul hn ih (by decide : (0:ℤ) ≤ 1) (by omega)
    omega

theorem core_pos (hm : 0 < m) (hN : 0 < N) : 0 < coreMoment m N := by
  rw [IsMultiplicative.multiplicative_factorization _ (core_mult m) hN.ne',
    Finsupp.prod,Nat.support_factorization]
  apply prod_pos
  intro p hp
  exact lt_of_lt_of_le zero_lt_one (core_prime_pos (Nat.prime_of_mem_primeFactors hp) hm _)

theorem moment_pos (d : ℕ) (hm : 0 < m) (hN : 0 < N) :
    0 < markSum (· ^ m) d N := by
  induction d generalizing N with
  | zero =>
    rw [mark_moment _ hm hN,amplified,pow_zero,mul_one]
    exact mul_pos (by positivity) (core_pos hm hN)
  | succ d ih =>
    rw [mark_rec _ d hN]
    exact sum_pos (fun _ ht => ih (Nat.pos_of_mem_divisors ht))
      ⟨1,Nat.one_mem_divisors.mpr hN.ne'⟩

theorem every_power {ps : List ℕ} (hi : independent ps) (hm : 0 < m) (hN : 0 < N) :
    0 < readSum (· ^ m) ps N := by
  rw [read_mark _ hi hN]
  exact moment_pos _ hm hN

#print axioms core_step
#print axioms core_prime_pos
#print axioms every_power
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
