import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Basic

/-!
Liu's factorial parity sum with an arbitrary additive mark on each integer.
The full sequence determines all marks at positive indices. At primes,
two consecutive readings already suffice if the mark at one vanishes.
The integer form also allows a divisibility test before taking logarithms.
-/
noncomputable section
open Finset ArithmeticFunction
namespace FieldTarget.LiuParity
variable {V : Type*} [AddCommGroup V]

def count (x : ℕ → V) (n : ℕ) := ∑ d ∈ range (n+1), (n/d) • x d

/-- Each mark contributes once when the quotient is odd. -/
def track (x : ℕ → V) (n : ℕ) := ∑ d ∈ range (n+1), ((n/d)%2) • x d

theorem parity_bit (n d : ℕ) : n/d - 2*((n/2)/d) = (n/d)%2 := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  omega

theorem recut (x : ℕ → V) (n : ℕ) : track x n = count x n - 2 • count x (n/2) := by
  have sub : range (n/2+1) ⊆ range (n+1) := range_mono (by omega)
  have he : count x (n/2) = ∑ d ∈ range (n+1), (n/2/d) • x d :=
    sum_subset sub fun d _ hd => by
      rw [Nat.div_eq_of_lt (show n/2 < d by simp only [mem_range] at hd; omega),zero_smul]
  rw [he, ← sum_nsmul, count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_smul, eq_sub_iff_add_eq, ← add_smul, Nat.div_div_eq_div_mul,
    Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem step (x : ℕ → V) (n : ℕ) :
    count x (n+1) = count x n + ∑ d ∈ (n+1).divisors, x d := by
  have he : count x n = ∑ d ∈ range (n+1+1), (n/d) • x d := by
    rw [sum_range_succ, Nat.div_eq_of_lt (Nat.lt_succ_self n), zero_smul,add_zero]
    rfl
  have hd : (n+1).divisors = (range (n+1+1)).filter (fun d => d ∣ n+1) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.1),h.1⟩,fun h => ⟨h.2,by omega⟩⟩
  rw [he, hd, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [Nat.succ_div,add_smul]
  split <;> simp

theorem prime_step (x : ℕ → V) (h : x 1 = 0) (p : ℕ) (hp : p.Prime) :
    track x p - track x (p-1) = x p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Nat.succ_sub_one,recut,recut,step,hp.divisors, sum_pair hp.one_lt.ne,h,zero_add]
  have hb : count x ((n+1)/2) = count x (n/2) := by
    by_cases h2 : n+1 = 2
    · have hn : n = 1 := by omega
      subst n
      change count x (0+1) = count x 0
      rw [step]
      simp [h]
    · have ho := hp.odd_of_ne_two h2
      obtain ⟨m, hm⟩ := ho
      rw [show (n+1)/2 = n/2 by omega]
  rw [hb]
  abel

theorem diagonal (x : ℕ → V) {n : ℕ} (hn : 0 < n) :
    track x n = (∑ d ∈ range n, ((n/d)%2) • x d) + x n := by
  rw [track,sum_range_succ,Nat.div_self hn]
  simp

/-- Reconstruct all the positive entries from the prefix readings. -/
theorem recovery {x y : ℕ → V} (N : ℕ) (hs : ∀ n ≤ N, track x n = track y n) :
    ∀ n ≤ N, 0 < n → x n = y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hpos
    have e := hs n hn
    rw [diagonal x hpos,diagonal y hpos] at e
    have eq : (∑ d ∈ range n, ((n/d)%2) • x d) = ∑ d ∈ range n, ((n/d)%2) • y d := by
      apply sum_congr rfl
      intro d hd
      by_cases h0 : d = 0
      · simp [h0]
      rw [ih d (mem_range.mp hd) ((mem_range.mp hd).le.trans hn) (by omega)]
    rw [eq] at e
    exact add_left_cancel e

def ink {A : Type*} [AddCommGroup A] [Module ℝ A] (b : ℕ → A) (d : ℕ) :=
  (vonMangoldt d) • b d

theorem unpaint {A : Type*} [AddCommGroup A] [Module ℝ A] (b : ℕ → A)
    (p : ℕ) (hp : p.Prime) :
    track (ink b) p - track (ink b) (p-1) = Real.log p • b p := by
  rw [prime_step (ink b) (by simp [ink]) p hp, ink,vonMangoldt_apply_prime hp]

theorem factorial (n : ℕ) : count (fun d => vonMangoldt d) n = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [step,ih,vonMangoldt_sum,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]

def liu (n : ℕ) := Real.log (n.factorial : ℝ) - 2 * Real.log ((n/2).factorial : ℝ)

theorem liu_eq (n : ℕ) : track (fun d => vonMangoldt d) n = liu n := by
  rw [recut, factorial, factorial, two_smul,liu,two_mul]

theorem liu_prime (p : ℕ) (hp : p.Prime) :
    liu p - liu (p-1) = Real.log p := by
  rw [← liu_eq, ← liu_eq, prime_step _ (by simp) _ hp, vonMangoldt_apply_prime hp]
end FieldTarget.LiuParity
end
#print axioms FieldTarget.LiuParity.unpaint
#print axioms FieldTarget.LiuParity.recovery
#print axioms FieldTarget.LiuParity.liu_prime
noncomputable section
namespace FieldTarget.LiuParity
open Finset

/-- At even inputs this is the central binomial coefficient. -/
def Q (n : ℕ) := n.factorial / ((n/2).factorial * (n/2).factorial)
theorem qmul (n : ℕ) : Q n * ((n/2).factorial * (n/2).factorial) = n.factorial :=
  Nat.div_mul_cancel ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
    (Nat.factorial_dvd_factorial (by omega)))

theorem qpos (n : ℕ) : 0 < Q n := by
  have h := qmul n
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,zero_mul] at h
  exact Nat.factorial_ne_zero n h.symm

theorem qlog (n : ℕ) : Real.log (Q n : ℝ) = liu n := by
  have h : (Q n:ℝ) * (((n/2).factorial:ℝ) * ((n/2).factorial:ℝ)) = (n.factorial:ℝ) := by
    exact_mod_cast qmul n
  have hq := qpos n
  rw [liu, ← h, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

theorem qstep (p : ℕ) (hp : p.Prime) : Q p = p * Q (p-1) := by
  by_cases h2 : p = 2
  · subst p; decide
  have ho : (p-1)/2 = p/2 := by obtain ⟨a,ha⟩ := hp.odd_of_ne_two h2; omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (p/2)) (Nat.factorial_pos (p/2)))
  rw [qmul, mul_assoc, ← ho, qmul]
  have hf := Nat.factorial_succ (p-1)
  rw [Nat.sub_add_cancel hp.pos] at hf
  exact hf

/-- A single integer D selects primes by divisibility. -/
def paintQ (D n : ℕ) := Nat.gcd (Q n) D
theorem qpaint (p D : ℕ) (hp : p.Prime) :
    paintQ D p = (if p ∣ D then p else 1) * paintQ D (p-1) := by
  have hc : Nat.Coprime p (Q (p-1)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hfac : p ∣ (p-1).factorial := hd.trans (dvd_of_mul_right_eq _ (qmul (p-1)))
    have := hp.dvd_factorial.mp hfac
    have := hp.pos
    omega
  rw [paintQ, qstep _ hp, Nat.gcd_comm, hc.gcd_mul D, Nat.gcd_comm D p,
    Nat.gcd_comm D (Q (p-1)), paintQ]
  by_cases hd : p ∣ D
  · rw [ite_eq_left hd, Nat.gcd_eq_left hd]
  · rw [ite_eq_right hd, hp.coprime_iff_not_dvd.mpr hd |>.gcd_eq_one]

def jump (a : ℕ → ℕ) (n : ℕ) := Real.log (a n : ℝ) - Real.log (a (n-1) : ℝ)

theorem jump_split (p D : ℕ) (hp : p.Prime) :
    jump (paintQ D) p = if p ∣ D then Real.log p else 0 := by
  have hpos := Nat.gcd_pos_of_pos_left D (qpos (p-1))
  change 0 < paintQ D (p-1) at hpos
  rw [jump,qpaint p D hp]
  by_cases hd : p ∣ D
  · have := hp.pos
    rw [ite_eq_left hd,ite_eq_left hd,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_sub_cancel_right]
  · simp [hd]

theorem jump_total (p : ℕ) (hp : p.Prime) : jump Q p = Real.log p := by
  rw [jump,qlog,qlog,liu_prime p hp]

theorem jump_rest (p D : ℕ) (hp : p.Prime) :
    jump (fun n => Q n / paintQ D n) p = if p ∣ D then 0 else Real.log p := by
  have h (n : ℕ) : Real.log ((Q n / paintQ D n : ℕ) : ℝ) =
      Real.log (Q n : ℝ) - Real.log (paintQ D n : ℝ) := by
    have hd : paintQ D n ∣ Q n := Nat.gcd_dvd_left _ _
    have h₁ := qpos n
    have h₂ : 0 < paintQ D n := Nat.gcd_pos_of_pos_left _ h₁
    rw [Nat.cast_div hd (by positivity), Real.log_div (by positivity) (by positivity)]
  rw [jump,h,h]
  have a := jump_split p D hp
  have b := jump_total p hp
  unfold jump at a b
  split_ifs at * <;> linarith

end FieldTarget.LiuParity
end
#print axioms FieldTarget.LiuParity.qpaint
#print axioms FieldTarget.LiuParity.jump_total
#print axioms FieldTarget.LiuParity.jump_rest
