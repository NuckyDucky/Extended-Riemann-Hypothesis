import OrbDicksonGrowth29

/-! Greedy synthesis in the scaled Dickson basis. Use the constant 1 at
index zero, since the trace polynomial W k 0 is the constant 2. -/
namespace PrimeOrb.Dickson29
open Polynomial

private theorem node_step {k j : ℕ} {B : ℤ} (hk : 3 ≤ k) (hB : 0 < B) :
    3*B*(k:ℤ)^j + B*(2*(k:ℤ)^(j+1)) ≤ 3*B*(k:ℤ)^(j+1) := by
  have h : (3:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk
  have step := mul_le_mul_of_nonneg_left h
    (mul_nonneg hB.le (pow_nonneg (Int.natCast_nonneg k) j))
  rw [pow_succ]
  linarith only [step]

/-- The input capacity at degree zero is B. At positive degree it is B
times the value of the current basis polynomial. -/
theorem greedy {k : ℕ} {B : ℤ} (hk : 3 ≤ k) (hB : 0 < B)
    (hcap : 2*(k:ℤ)^3 ≤ B^2) (j : ℕ) (hj : j ≤ k)
    (n : ℤ) (hn : 0 ≤ n) (hn0 : j = 0 → n ≤ B)
    (hnj : 1 ≤ j → n ≤ B*(W k j).eval B) :
    ∃ P : ℤ[X], P.eval B = n ∧ P.natDegree ≤ j ∧
      ∀ z : ℤ, |z| ≤ 2*(k:ℤ) → |P.eval z| ≤ 3*B*(k:ℤ)^j := by
  induction j generalizing n with
  | zero =>
    refine ⟨C n, by rw [eval_C], (natDegree_C n).le, ?_⟩
    intro z _
    rw [eval_C, abs_of_nonneg hn, pow_zero, mul_one]
    linarith only [hn0 rfl,hB]
  | succ j ih =>
    let A := (W k (j+1)).eval B
    have ha : 0 < A := (W_growth hk hB hcap (Nat.succ_pos j) hj).1
    let q := n / A
    let r := n % A
    have hq : 0 ≤ q := (Int.ediv_nonneg_iff_of_pos ha).mpr hn
    have hr : 0 ≤ r := Int.emod_nonneg n ha.ne'
    have hrA : r < A := Int.emod_lt_of_pos n ha
    have eq : r + A*q = n := Int.emod_add_mul_ediv n A
    have hqB : q ≤ B := by
      have hnB : n ≤ B*A := hnj (Nat.succ_pos j)
      refine le_of_mul_le_mul_left ?_ ha
      rw [mul_comm A B]
      linarith only [eq,hr,hnB]
    have hzero : j = 0 → r ≤ B := by
      intro hj0
      have e : A = B := by unfold A; rw [hj0]; exact W_first k B
      exact hrA.le.trans_eq e
    have hnext : 1 ≤ j → r ≤ B*(W k j).eval B := by
      intro hj1
      exact hrA.le.trans (W_growth hk hB hcap hj1 (Nat.le_of_succ_le hj)).2.2.2
    obtain ⟨P,he,hd,hz⟩ := ih (Nat.le_of_succ_le hj) r hr hzero hnext
    refine ⟨P + C q * W k (j+1), ?_, ?_, ?_⟩
    · rw [eval_add, he, eval_mul, eval_C, mul_comm q]
      exact eq
    · refine (natDegree_add_le _ _).trans (max_le (hd.trans (Nat.le_succ j)) ?_)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact degree_bound k (j+1)
    · intro z h
      rw [eval_add, eval_mul, eval_C]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hq]
      have hb := eval_bound k (j+1) (by omega) z h
      exact (add_le_add (hz z h) (mul_le_mul hqB hb (abs_nonneg _) hB.le)).trans
        (node_step hk hB)

/-- Sign restoration for inputs up to the inclusive capacity B times W k k at B. -/
theorem lift_of_capacity {k : ℕ} {B x : ℤ} (hk : 3 ≤ k) (hB : 0 < B)
    (hcap : 2*(k:ℤ)^3 ≤ B^2) (hx : |x| ≤ B*(W k k).eval B) :
    ∃ P : ℤ[X], P.eval B = x ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ 2*(k:ℤ) → |P.eval z| ≤ 3*B*(k:ℤ)^k := by
  obtain ⟨P,he,hd,hz⟩ := greedy hk hB hcap k le_rfl |x| (abs_nonneg x)
    (by intro h; omega) (fun _ => hx)
  rcases le_total 0 x with h|h
  · exact ⟨P,he.trans (abs_of_nonneg h),hd,hz⟩
  · refine ⟨-P,?_,?_,?_⟩
    · rw [eval_neg,he,abs_of_nonpos h,neg_neg]
    · rw [natDegree_neg]
      exact hd
    · intro z h
      rw [eval_neg,abs_neg]
      exact hz z h

theorem scalar_lift {k : ℕ} {B x : ℤ} (hk : 3 ≤ k) (hB : 0 < B)
    (hcap : 2*(k:ℤ)^3 ≤ B^2) (hx : 2*|x| ≤ B^(k+1)) :
    ∃ P : ℤ[X], P.eval B = x ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ 2*(k:ℤ) → |P.eval z| ≤ 3*B*(k:ℤ)^k := by
  apply lift_of_capacity hk hB hcap
  have lower := (W_growth hk hB hcap (show 1 ≤ k by omega) le_rfl).2.1
  rw [pow_succ' B k] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left lower hB.le]

#print axioms node_step
#print axioms greedy
#print axioms lift_of_capacity
#print axioms scalar_lift
end PrimeOrb.Dickson29

