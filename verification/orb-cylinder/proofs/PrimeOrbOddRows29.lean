import LiuParity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Odd marks from even factorial readings

The reconstruction works in any additive commutative group. All calls
to the input sequence use the format e n = LiuParity.track x (2*n).
-/

noncomputable section
namespace FieldTarget.OddRows
open Finset ArithmeticFunction
open LiuParity (track recut)
variable {V : Type*} [AddCommGroup V]

def Supported (L : ℕ) (x : ℕ → V) : Prop :=
  ∀ d, (d < L ∨ d % 2 = 0) → x d = 0

def divSum (x : ℕ → V) (n : ℕ) : V := ∑ d ∈ n.divisors, x d

def oddSum (x : ℕ → V) (m : ℕ) : V :=
  ∑ n ∈ Ioc 0 m, if n % 2 = 1 then divSum x n else 0

def half (m : ℕ) := (m+1)/2

variable {L : ℕ} {x : ℕ → V}

theorem div_even (hx : Supported L x) (n : ℕ) :
    divSum x (2*n) = divSum x n := by
  by_cases hn : n = 0
  · simp [hn]
  have h2 : 2*n ≠ 0 := by omega
  refine (sum_subset (Nat.divisors_subset_of_dvd h2 (dvd_mul_left n 2)) ?_).symm
  intro d hd h
  refine hx d (Or.inr ?_)
  by_contra he
  have hp : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬ 2 ∣ d from fun h => he (Nat.dvd_iff_mod_eq_zero.mp h))).symm
  exact h (Nat.mem_divisors.mpr ⟨hp.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd), hn⟩)

theorem decompose (hx : Supported L x) (n : ℕ) :
    LiuParity.count x n = oddSum x n + LiuParity.count x (n/2) := by
  induction n with
  | zero => simp [oddSum]
  | succ n ih =>
    rw [LiuParity.step, ih]
    change oddSum x n + LiuParity.count x (n/2) + divSum x (n+1) = _
    have ha : oddSum x (n+1) = oddSum x n +
        (if (n+1)%2 = 1 then divSum x (n+1) else 0) :=
      sum_Ioc_succ_top (Nat.zero_le n) _
    rw [ha]
    by_cases ho : (n+1)%2 = 1
    · rw [if_pos ho, show (n+1)/2 = n/2 by omega]
      abel
    · have h : divSum x (n+1) = divSum x (n/2+1) := by
        simpa only [show 2*(n/2+1) = n+1 by omega] using div_even hx (n/2+1)
      rw [if_neg ho, add_zero, h, show (n+1)/2 = n/2+1 by omega,
        LiuParity.step x (n/2), add_assoc] <;> rfl

theorem odd_round (x : ℕ → V) (m : ℕ) : oddSum x (2*half m) = oddSum x m := by
  by_cases h : 2*half m = m
  · rw [h]
  have e : 2*half m = m+1 := by unfold half at *; omega
  rw [e, oddSum, sum_Ioc_succ_top (Nat.zero_le m),
    if_neg (show ¬ (m+1)%2 = 1 by omega), add_zero] <;> rfl

theorem odd_read (hx : Supported L x) (m : ℕ) :
    oddSum x m = track x (2*half m) + LiuParity.count x (half m) := by
  rw [recut, decompose hx (2*half m), odd_round, show 2*half m/2 = half m by omega,
    two_smul]
  abel

theorem small (hx : Supported L x) {m : ℕ} (hm : m < L) :
    LiuParity.count x m = 0 := by
  refine sum_eq_zero fun d hd => ?_
  rw [hx d (Or.inl (by have := mem_range.mp hd; omega)), smul_zero]

/-- Reconstruct the cumulative divisor sum by balanced splitting. -/
def recover (L : ℕ) (e : ℕ → V) (m : ℕ) : V :=
  if L ≤ m ∧ 2 ≤ m then
    e (half m) + recover L e (half m) + recover L e (m/2)
  else 0
termination_by m
decreasing_by all_goals first | omega | (unfold half; omega)

theorem recover_eq (hL : 2 ≤ L) (hx : Supported L x) (m : ℕ) :
    recover L (fun n => track x (2*n)) m = LiuParity.count x m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [recover]
    split_ifs with h
    · rw [ih (half m) (by unfold half; omega), ih (m/2) (by omega),
        ← odd_read hx, ← decompose hx]
    · exact (small hx (by omega)).symm

/-- One initial row and a balanced tree recover the odd divisor sum. -/
def oddRead (L : ℕ) (e : ℕ → V) (m : ℕ) : V :=
  if L ≤ m then e (half m) + recover L e (half m) else 0

theorem oddRead_eq (hL : 2 ≤ L) (hx : Supported L x) (m : ℕ) :
    oddRead L (fun n => track x (2*n)) m = oddSum x m := by
  rw [oddRead]
  split_ifs with h
  · rw [recover_eq hL hx, odd_read hx m]
  · have e := decompose hx m
    rw [small hx (by omega : m < L), small hx (by omega : m/2 < L), add_zero] at e
    exact e

/-- Reindex arbitrary additive group sums over divisors by their two factors. -/
theorem hyperbola (F : ℕ → ℕ → V) (U : ℕ) :
    (∑ n ∈ Ioc 0 U, ∑ a ∈ n.divisorsAntidiagonal, F a.1 a.2) =
      ∑ u ∈ Ioc 0 U, ∑ r ∈ Ioc 0 (U/u), F u r := by
  trans ∑ a ∈ Ioc 0 U ×ˢ Ioc 0 U with a.1*a.2 ≤ U, F a.1 a.2
  · trans ∑ n ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U ×ˢ Ioc 0 U with a.1*a.2 = n, F a.1 a.2
    · refine sum_congr rfl fun n hn => ?_
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le
        (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
    · simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      have hp : 0 < a.1*a.2 := Nat.mul_pos
        (mem_Ioc.mp (mem_product.mp ha).1).1 (mem_Ioc.mp (mem_product.mp ha).2).1
      simp [hp]
  · rw [sum_filter, sum_product]
    refine sum_congr rfl fun u hu => ?_
    have hp := (mem_Ioc.mp hu).1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [mem_filter, mem_Ioc, Nat.mul_comm u r, ← Nat.le_div_iff_mul_le hp]
    have := Nat.div_le_self U u
    omega

/-- The finite inverse is linear over the integers. -/
def inverse (L U : ℕ) (e : ℕ → V) : V :=
  ∑ u ∈ Ioc 0 U, if u%2 = 1 then moebius u • oddRead L e (U/u) else 0

theorem exact_total (hL : 2 ≤ L) (hx : Supported L x) (U : ℕ) :
    inverse L U (fun n => track x (2*n)) = ∑ n ∈ Ioc 0 U, x n := by
  let F : ℕ → ℕ → V := fun u r =>
    if (u*r)%2 = 1 then moebius u • divSum x r else 0
  trans ∑ u ∈ Ioc 0 U, ∑ r ∈ Ioc 0 (U/u), F u r
  · refine sum_congr rfl fun u _ => ?_
    rw [oddRead_eq hL hx]
    by_cases hu : u%2 = 1
    · rw [if_pos hu, oddSum, Finset.smul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [F, Nat.mul_mod u r 2, hu, one_mul, Nat.mod_mod]
      by_cases hr : r % 2 = 1 <;> simp [hr]
    · rw [if_neg hu]
      symm
      refine sum_eq_zero fun r _ => ?_
      simp [F, Nat.mul_mod u r 2, show u%2 = 0 by omega]
  · rw [← hyperbola]
    refine sum_congr rfl fun n hn => ?_
    have e : (∑ a ∈ n.divisorsAntidiagonal, moebius a.1 • divSum x a.2) = x n :=
      (sum_eq_iff_sum_smul_moebius_eq (f := x) (g := divSum x)).mp
        (fun _ _ => rfl) n (mem_Ioc.mp hn).1
    by_cases ho : n%2 = 1
    · refine Eq.trans (sum_congr rfl ?_) e
      intro a ha
      exact if_pos (by rw [(Nat.mem_divisorsAntidiagonal.mp ha).1]; exact ho)
    · rw [hx n (Or.inr (by omega))]
      refine sum_eq_zero fun a ha => ?_
      exact if_neg (by rw [(Nat.mem_divisorsAntidiagonal.mp ha).1]; exact ho)

end FieldTarget.OddRows
end
#print axioms FieldTarget.OddRows.decompose
#print axioms FieldTarget.OddRows.odd_read
#print axioms FieldTarget.OddRows.recover_eq
#print axioms FieldTarget.OddRows.hyperbola
#print axioms FieldTarget.OddRows.exact_total

