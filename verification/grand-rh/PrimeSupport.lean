import Mathlib

/-! The same prime-power addresses for every normalized multiplicative
complex sequence. This is a formal Dirichlet convolution calculation.
No analytic continuation or convergence hypothesis is needed. -/
noncomputable section
namespace GrandRH.PrimeSupport
open Finset ArithmeticFunction
open scoped LSeries.notation

abbrev AF := ArithmeticFunction ℂ

def logSeq (a : AF) : AF := ⟨LSeries.logMul a, by simp [LSeries.logMul]⟩

def channel (a : AF) : AF := Ring.inverse a * logSeq a

theorem unit {a : AF} (h : a 1 = 1) : IsUnit a :=
  ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (h.symm ▸ isUnit_one)

theorem equation {a : AF} (h : a 1 = 1) : a * channel a = logSeq a :=
  Ring.mul_inverse_cancel_left _ _ (unit h)

theorem unique {a c : AF} (h : a 1 = 1) (he : a*c=logSeq a) : c=channel a := by
  exact (unit h).mul_right_inj.mp (he.trans (equation h).symm)

theorem at_one {a : AF} (h : a 1 = 1) : channel a 1 = 0 := by
  have he := congrArg (fun b : AF => b 1) (equation h)
  simpa [mul_apply_one, h, logSeq, LSeries.logMul] using he

/-- The divisor sum after discarding all other addresses. -/
def localSum (a c : AF) (n : ℕ) : ℂ :=
  ∑ k ∈ n.divisors.filter IsPrimePow, a (n/k) * c k

def thin (c : AF) : AF := ⟨fun n => if IsPrimePow n then c n else 0, by simp⟩

theorem local_eq (a c : AF) (n : ℕ) : localSum a c n = (a * thin c) n := by
  rw [localSum, sum_filter, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun i j => a i * thin c j)]
  simp [thin, mul_ite]

theorem at_power {a : AF} (h : a 1 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    localSum a (channel a) (p^k) = logSeq a (p^k) := by
  rw [local_eq, ← equation h]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun i j => a i * thin (channel a) j),
    Nat.sum_divisorsAntidiagonal' (fun i j => a i * channel a j)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨j,_,rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hd
  rcases eq_or_ne j 0 with he|he
  · simp [he, thin, at_one h]
  · have hh : IsPrimePow (p^j) := (isPrimePow_pow_iff he).mpr hp.prime.isPrimePow
    simp [thin,hh]

theorem join (a c : AF) {m n : ℕ} (h : m.Coprime n)
    (hm : ∀ k ∈ m.divisors.filter IsPrimePow, a (m / k * n) = a (m/k) * a n)
    (hn : ∀ k ∈ n.divisors.filter IsPrimePow, a (m * (n/k)) = a m * a (n/k)) :
    localSum a c (m*n) = localSum a c m * a n + a m * localSum a c n := by
  unfold localSum
  rw [Nat.mul_divisors_filter_prime_pow h,filter_union,
    sum_union (Nat.disjoint_divisors_filter_isPrimePow h),sum_mul,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hd := (Nat.mem_divisors.mp (mem_filter.mp hi).1).1
    rw [Nat.mul_comm m n,Nat.mul_div_assoc _ hd,Nat.mul_comm n (m/i),hm i hi]
    ring
  · apply sum_congr rfl
    intro i hi
    have hd := (Nat.mem_divisors.mp (mem_filter.mp hi).1).1
    rw [Nat.mul_div_assoc _ hd,hn i hi]
    ring

theorem log_rule (a : AF) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    logSeq a (m*n) = ((Real.log m + Real.log n : ℝ) : ℂ) * a (m*n) := by
  change Complex.log ((↑(m*n : ℕ)) : ℂ) * a (m*n) = _
  rw [← Complex.ofReal_natCast,← Real.log_mul (by positivity) (by positivity),
    Nat.cast_mul, Complex.ofReal_log (by positivity)]

theorem all_equations {a : AF} (ha : a.IsMultiplicative) (n : ℕ) :
    localSum a (channel a) n = logSeq a n := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp [localSum]
  · intro p k hp
    exact at_power ha.1 hp k
  intro x y hx hy hxy ihx ihy
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  rw [join _ _ hxy, ihx, ihy, log_rule _ hx' hy', ha.2 hxy]
  · change Complex.log x * a x * a y + a x * (Complex.log y * a y) = _
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity),← Complex.ofReal_log (by positivity)]
    push_cast
    ring
  · exact fun i hi => ha.2 (hxy.coprime_dvd_left (Nat.div_dvd_of_dvd
      (Nat.mem_divisors.mp (mem_filter.mp hi).1).1))
  · exact fun i hi => ha.2 (hxy.coprime_dvd_right (Nat.div_dvd_of_dvd
      (Nat.mem_divisors.mp (mem_filter.mp hi).1).1))

theorem support {a : AF} (ha : a.IsMultiplicative) (n : ℕ) (hne : channel a n ≠ 0) :
    IsPrimePow n := by
  have he : a * thin (channel a) = logSeq a := by
    ext i
    rw [← local_eq, all_equations ha]
  have eq := unique ha.1 he
  by_contra hn
  have h := congrArg (fun c : AF => c n) eq
  simp [thin,hn,hne.symm] at h

/-- A normalized sequence can use prime powers alone exactly when it
factors over coprime indices. There is no converse assumption on zeros. -/
theorem multiplicative {a : AF} (h : a 1 = 1)
    (hs : ∀ n, channel a n ≠ 0 → IsPrimePow n) : a.IsMultiplicative := by
  have hc : thin (channel a) = channel a := by
    ext n
    by_cases he : channel a n = 0
    · simp [thin,he]
    · simp [thin,hs n he]
  have hl (n : ℕ) : localSum a (channel a) n = logSeq a n := by
    rw [local_eq, hc, equation h]
  have aux (z : ℕ) : ∀ x y : ℕ, x*y = z → 0 < x → 0 < y → x.Coprime y →
      a (x*y) = a x * a y := by
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      intro x y eq hx hy cop
      by_cases hx' : x = 1
      · simp [hx', h]
      have hi : 1 < x := by omega
      have hm : ∀ k ∈ x.divisors.filter IsPrimePow, a (x/k*y) = a (x/k)*a y := by
        intro k hk
        obtain ⟨hd,hp⟩ := mem_filter.mp hk
        have hd' := (Nat.mem_divisors.mp hd).1
        have hl' : x/k*y < z := eq ▸ Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hx hp.one_lt) hy
        exact ih _ hl' _ _ rfl
          (Nat.div_pos (Nat.le_of_dvd hx hd') (by have := hp.one_lt; omega))
          hy (cop.coprime_dvd_left (Nat.div_dvd_of_dvd hd'))
      have hn : ∀ k ∈ y.divisors.filter IsPrimePow, a (x*(y/k)) = a x*a (y/k) := by
        intro k hk
        obtain ⟨hd,hp⟩ := mem_filter.mp hk
        have hd' := (Nat.mem_divisors.mp hd).1
        have hl' : x*(y/k) < z := eq ▸ Nat.mul_lt_mul_of_pos_left (Nat.div_lt_self hy hp.one_lt) hx
        exact ih _ hl' _ _ rfl hx
          (Nat.div_pos (Nat.le_of_dvd hy hd') (by have := hp.one_lt; omega))
          (cop.coprime_dvd_right (Nat.div_dvd_of_dvd hd'))
      have he := join a (channel a) cop hm hn
      rw [hl,hl,hl,log_rule _ hx hy] at he
      have hpos : 0 < Real.log (x : ℝ) + Real.log (y : ℝ) :=
        add_pos_of_pos_of_nonneg (Real.log_pos (by exact_mod_cast hi))
          (Real.log_nonneg (by exact_mod_cast hy))
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
      rw [he]
      change Complex.log x * a x * a y + a x * (Complex.log y * a y) = _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity)]
      push_cast
      ring
  exact ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨h,fun {x y} hx hy => aux (x*y) x y rfl (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)⟩

theorem support_iff {a : AF} (h : a 1 = 1) :
    (∀ n, channel a n ≠ 0 → IsPrimePow n) ↔ a.IsMultiplicative :=
  ⟨multiplicative h, support⟩

/-- Even for a nonmultiplicative input each prime's entire channel
is determined by this one recursion on its local sequence. -/
theorem local_rule {a : AF} (h : a 1 = 1) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (∑ j ∈ range (r+1), a (p^(r-j)) * channel a (p^j)) =
       r * Complex.log p * a (p^r) := by
  have he := congrArg (fun f : AF => f (p^r)) (equation h)
  change (a * channel a) (p^r) = Complex.log (↑(p^r : ℕ)) * a (p^r) at he
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => a i * channel a j),
    Nat.sum_divisors_prime_pow hp] at he
  have hl : Complex.log (↑(p^r : ℕ)) = (r:ℂ) * Complex.log p := by
    rw [← Complex.ofReal_natCast (p^r), ← Complex.ofReal_natCast p,
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  rw [hl] at he
  rw [← he]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hj)) hp.pos]

#print axioms multiplicative
#print axioms support_iff
#print axioms local_rule
#print axioms unit
#print axioms equation
#print axioms unique
#print axioms at_one
#print axioms local_eq
#print axioms at_power
#print axioms join
#print axioms log_rule
#print axioms all_equations
#print axioms support
end GrandRH.PrimeSupport
