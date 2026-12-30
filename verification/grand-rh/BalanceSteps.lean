import Mathlib

/-!
Sliding a balanced word in a two-letter alphabet, then choosing seams that
cannot be zero. A split is 1 and a cycle is 0 in the counting stream.
The signed stream has values -2 and +1 respectively.
-/
namespace GrandRH.BalanceSteps
open Finset

def count (x : ℕ → ℤ) (a n : ℕ) := ∑ i ∈ range n, x (a+i)
def balance (x : ℕ → ℤ) (a n : ℕ) : ℤ := n - 3 * count x a n

theorem shift (x : ℕ → ℤ) (a n : ℕ) :
    count x (a+1) n = count x a n + x (a+n) - x a := by
  have h := sum_range_succ' (fun i => x (a+i)) n
  rw [sum_range_succ] at h
  simp only [Nat.add_zero, ← Nat.add_assoc] at h
  unfold count
  simp only [show ∀ i, a+1+i = a+i+1 from fun i => by omega]
  linear_combination -h

theorem batch (x : ℕ → ℤ) (r n : ℕ) :
    ∑ i ∈ range r, count x (i*n) n = count x 0 (r*n) := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.succ_mul]
    simp [count, sum_range_add]

/-- If r adjacent whole blocks collectively miss the target by less than r,
some sliding block hits the target exactly. No probabilistic input. -/
theorem slide (x : ℕ → ℤ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (r n : ℕ) (target : ℤ) (h : |count x 0 (r*n) - r*target| < (r:ℤ)) :
    ∃ a, a+n ≤ r*n ∧ count x a n = target := by
  have hr : 0 < r := by exact_mod_cast lt_of_le_of_lt (abs_nonneg _) h
  have hn : n ≤ r*n := Nat.le_mul_of_pos_left n hr
  have near (a : ℕ) :
      count x a n - 1 ≤ count x (a+1) n ∧ count x (a+1) n ≤ count x a n + 1 := by
    rw [shift]
    rcases hx a with ha|ha <;> rcases hx (a+n) with hb|hb <;> omega
  have slot (i : ℕ) (hi : i ∈ range r) : i*n+n ≤ r*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (mem_range.mp hi)
  by_contra! no
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rcases lt_or_gt_of_ne (no 0 (by simpa using hn)) with small | big
  · have below (a : ℕ) (ha : a+n ≤ r*n) : count x a n ≤ target-1 := by
      induction a with
      | zero => omega
      | succ a ih =>
        have := ih (by omega)
        have := (near a).2
        have := no (a+1) ha
        omega
    have v : ∑ i ∈ range r, count x (i*n) n ≤ ∑ _i ∈ range r, (target-1) :=
      sum_le_sum fun i hi => below _ (slot i hi)
    rw [batch, sum_const, card_range, nsmul_eq_mul] at v
    linarith
  · have above (a : ℕ) (ha : a+n ≤ r*n) : target+1 ≤ count x a n := by
      induction a with
      | zero => omega
      | succ a ih =>
        have := ih (by omega)
        have := (near a).1
        have := no (a+1) ha
        omega
    have v : ∑ _i ∈ range r, (target+1) ≤ ∑ i ∈ range r, count x (i*n) n :=
      sum_le_sum fun i hi => above _ (slot i hi)
    rw [batch, sum_const, card_range, nsmul_eq_mul] at v
    linarith

/-- Length 3 floor(k/2). The k-1 internal cuts skip multiples of three. -/
def length (k : ℕ) := 3*(k/2)
def cut (k j : ℕ) := if j = k then length k else (3*j-1)/2

theorem endpoints (k : ℕ) (hk : 2 ≤ k) :
    cut k 0 = 0 ∧ cut k k = length k := by
  unfold cut
  split_ifs <;> omega

theorem sections (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : j < k) :
    cut k j < cut k (j+1) ∧ cut k (j+1) ≤ cut k j + 2 := by
  unfold cut length
  split_ifs <;> omega

theorem internal (x : ℕ → ℤ) (a k j : ℕ) (hj : 0 < j) (hj' : j < k) :
    balance x a (cut k j) ≠ 0 := by
  unfold balance cut
  split_ifs <;> omega

theorem active (x : ℕ → ℤ) (a k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : j < k) :
    balance x (a+cut k j) (cut k (j+1)-cut k j) ≠ 0 := by
  have := sections k hk j hj
  unfold balance
  omega

theorem several (x : ℕ → ℤ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (r k : ℕ) (hk : 2 ≤ k)
    (h : |count x 0 (r*length k) - (r:ℤ)*((k/2:ℕ):ℤ)| < (r:ℤ)) :
    ∃ a, a+length k ≤ r*length k ∧ balance x a (length k) = 0 ∧
      (∀ j, 0 < j → j < k → balance x a (cut k j) ≠ 0) ∧
      (∀ j, j < k → balance x (a+cut k j) (cut k (j+1)-cut k j) ≠ 0) := by
  obtain ⟨a,ha,b⟩ := slide x hx r (length k) _ h
  refine ⟨a,ha,?_,internal x a k,active x a k hk⟩
  rw [balance,b]
  unfold length
  push_cast
  ring

#print axioms shift
#print axioms batch
#print axioms slide
#print axioms endpoints
#print axioms sections
#print axioms internal
#print axioms active
#print axioms several
end GrandRH.BalanceSteps
