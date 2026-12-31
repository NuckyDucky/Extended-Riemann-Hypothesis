import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Sign and support of the delayed exterior coefficient table. All coefficient
identities use Dirichlet multiplication. The Euler-table hypothesis explicitly
allows repeated prime powers, missing Euler factors and exceptional primes. -/
namespace DelaySign31

abbrev AF := ArithmeticFunction ℤ

theorem binomial_majorant (g k : ℕ) :
    |(-1 : ℤ)^k * g.choose k| ≤ (g.multichoose k : ℤ) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  rw [Nat.multichoose_eq]
  cases k with
  | zero => simp
  | succ k =>
    exact Int.ofNat_le.mpr (Nat.choose_le_choose _ (by omega))

/-- An allowed positive prime power is the kth multiple of its local
residue degree and has the indicated pair of binomial coefficients. -/
def EulerTable (H u : AF) : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    (H (p^e) = 0 ∧ u (p^e) = 0) ∨
    ∃ g k : ℕ, H (p^e) = (g.multichoose k : ℤ) ∧
               u (p^e) = (-1 : ℤ)^k * g.choose k

theorem domination {H u : AF} (hH : H.IsMultiplicative) (hu : u.IsMultiplicative)
    (tab : EulerTable H u) (n : ℕ) : |u n| ≤ H n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    rcases tab p e hp he with ⟨h, h'⟩ | ⟨g,k,h,h'⟩
    · simp [h,h']
    · rw [h,h']
      exact binomial_majorant g k
  | zero => simp
  | one => simp [hH.map_one,hu.map_one]
  | coprime a b _ _ hab ha hb =>
    rw [hu.map_mul_of_coprime hab, hH.map_mul_of_coprime hab, abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem conv_nonneg {f g : AF} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (hf d.1) (hg d.2)

theorem pow_nonneg {f : AF} (hf : ∀ n, 0 ≤ f n) (r n : ℕ) : 0 ≤ (f^r) n := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply]
    split <;> omega
  | succ r ih =>
    rw [pow_succ]
    exact conv_nonneg ih hf n

/-- Sign-normalized form of the delayed table for arbitrary r. -/
theorem normalize (H u : AF) (r : ℕ) :
    (-1 : AF)^r * (u * (1-H)^r) = u * (H-1)^r := by
  rw [← mul_assoc, mul_comm ((-1 : AF)^r), mul_assoc, ← mul_pow]
  simp

theorem factor {H u : AF} (hinv : u * H = 1) (r : ℕ) :
    u * (H-1)^(r+2) = (H+u-(1+1)) * (H-1)^r := by
  have h : u * (H-1)^2 = H+u-(1+1) := by
    calc
      _ = (u*H)*H+u-((u*H)+(u*H)) := by ring
      _ = _ := by rw [hinv, one_mul]
  rw [pow_add, mul_comm ((H-1)^r), ← mul_assoc, h]

/-- Every coefficient of the sign-normalized table is nonnegative from
r = 2 onward. The hypotheses are all finite statements about H and u. -/
theorem signed_nonneg {H u : AF} (hH : H.IsMultiplicative) (hu : u.IsMultiplicative)
    (tab : EulerTable H u) (hinv : u * H = 1) (r n : ℕ) :
    0 ≤ ((-1 : AF)^(r+2) * (u * (1-H)^(r+2))) n := by
  rw [normalize, factor hinv]
  apply conv_nonneg
  · intro m
    change 0 ≤ H m + u m - ((1 : AF) m + (1 : AF) m)
    by_cases hm : m = 1
    · simp [hm,hH.map_one,hu.map_one]
    · rw [ArithmeticFunction.one_apply_ne hm]
      have h := (abs_le.mp (domination hH hu tab m)).1
      omega
  · apply pow_nonneg
    intro m
    change 0 ≤ H m - (1 : AF) m
    by_cases hm : m = 1
    · simp [hm,hH.map_one]
    · rw [ArithmeticFunction.one_apply_ne hm, sub_zero]
      exact (abs_nonneg _).trans (domination hH hu tab m)

/-- A lower support bound relative to any superadditive count on
positive integers. The count may be defined by weighted valuations. -/
def Support (f : AF) (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ n : ℕ, w n < r → f n = 0

theorem support_mul {f g : AF} {w : ℕ → ℕ} {r s : ℕ}
    (add : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → w m + w n ≤ w (m*n))
    (hf : Support f w r) (hg : Support g w s) : Support (f*g) w (r+s) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have h := add d.1 d.2 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
    (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)
  rw [(Nat.mem_divisorsAntidiagonal.mp hd).1] at h
  by_cases hr : w d.1 < r
  · rw [hf _ hr, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem delayed_support {H : AF} (u : AF) (w : ℕ → ℕ)
    (add : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → w m + w n ≤ w (m*n))
    (unit : H 1 = 1) (pos : ∀ n, n ≠ 1 → H n ≠ 0 → 1 ≤ w n)
    (r : ℕ) : Support (u * (1-H)^r) w r := by
  induction r with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    apply support_mul add ih
    intro n hn
    change (1 : AF) n - H n = 0
    by_cases h : n = 1
    · simp [h,unit]
    · have h' : H n = 0 := by
        by_contra h0
        exact (Nat.not_le.mpr hn) (pos n h h0)
      rw [ArithmeticFunction.one_apply_ne h,h',sub_zero]

/-- The trace left after degree one is matched. All symbols are real
or rational after clearing the factor two, and no division is needed. -/
theorem twice_residual {R : Type*} [CommRing R] (N j h h₂ D : R)
    (regular : h^2 = D*h) :
    (N^2-j^2)*h^2 - (N+j)*h₂ =
      (N+j)*(h^2-h₂ + D*(N-j-1)*h) := by
  calc
    _ = (N+j)*(h^2-h₂ + (N-j-1)*h^2) := by ring
    _ = _ := by rw [regular]; ring

end DelaySign31

#print axioms DelaySign31.binomial_majorant
#print axioms DelaySign31.domination
#print axioms DelaySign31.conv_nonneg
#print axioms DelaySign31.pow_nonneg
#print axioms DelaySign31.normalize
#print axioms DelaySign31.factor
#print axioms DelaySign31.signed_nonneg
#print axioms DelaySign31.support_mul
#print axioms DelaySign31.delayed_support
#print axioms DelaySign31.twice_residual

