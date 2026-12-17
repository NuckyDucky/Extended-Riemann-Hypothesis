import LiuAverageAngularSector

noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset Real

def gate (X M : ℕ) (s : Point → Prop) [DecidablePred s] := M.gcd (mask X s)

theorem gate_pos (X M : ℕ) (s : Point → Prop) [DecidablePred s] : 0 < gate X M s := by
  rw [gate,Nat.gcd_comm]
  exact Nat.gcd_pos_of_pos_left _ (clean_pos _ _)

theorem gate_le (X M : ℕ) (s : Point → Prop) [DecidablePred s] :
    gate X M s ∣ sieve X :=
  dvd_trans (Nat.gcd_dvd_right M (mask X s)) (Nat.gcd_dvd_left _ _)

theorem gate_factor (X M : ℕ) (s : Point → Prop) [DecidablePred s] {p : ℕ} (hp : p.Prime) :
    (gate X M s).factorization p = if p ∣ M ∧ p ∣ mask X s then 1 else 0 := by
  have he := (Nat.factorization_le_iff_dvd (gate_pos X M s).ne' (sieve_pos X).ne').mpr
    (gate_le X M s) p
  rw [sieve_factor hp] at he
  have hv := hp.dvd_iff_one_le_factorization (gate_pos X M s).ne'
  rw [show p ∣ gate X M s ↔ p ∣ M ∧ p ∣ mask X s from Nat.dvd_gcd_iff] at hv
  split_ifs at * <;> omega

theorem complementary (X M : ℕ) (s : Point → Prop) [DecidablePred s] :
    gate X M s * gate X M (fun z => ¬s z) = gate X M (fun _ => True) := by
  apply Nat.eq_of_factorization_eq (mul_ne_zero (gate_pos _ _ _).ne' (gate_pos _ _ _).ne')
    (gate_pos _ _ _).ne'
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (gate_pos _ _ _).ne' (gate_pos _ _ _).ne', Finsupp.add_apply,
      gate_factor _ _ _ hp,gate_factor _ _ _ hp,gate_factor _ _ _ hp]
    by_cases hs : ∃ z ∈ annulus X, N z = p
    · obtain ⟨z,hz,hn⟩ := hs
      simp only [mask_at hp _ hz hn]
      by_cases h : s z <;> simp [h]
    · simp only [mask_dvd hp]
      have h (z : Point) (hz : z ∈ annulus X) : N z ≠ p := fun he => hs ⟨z,hz,he⟩
      split_ifs <;> first | rfl | grind
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem complementary_height (X M : ℕ) (s : Point → Prop) [DecidablePred s] :
    log (gate X M s : ℝ) + log (gate X M (fun z => ¬s z) : ℝ) ≤ X * log 4 := by
  rw [← log_mul (by exact_mod_cast (gate_pos X M s).ne')
    (by exact_mod_cast (gate_pos X M (fun z => ¬s z)).ne'), ← Nat.cast_mul, complementary,
    ← log_pow]
  exact log_le_log (by exact_mod_cast gate_pos _ _ _)
    (by exact_mod_cast (Nat.le_of_dvd (sieve_pos X) (gate_le X M (fun _ => True))).trans (sieve_le X))

def digit (q j : ℕ) := q / 2^j % 2

theorem digits (q B : ℕ) :
    (∑ j ∈ range B, 2^j * digit q j) + 2^B * (q / 2^B) = q := by
  induction B with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul, add_assoc,
      mul_assoc (2^b), ← mul_add, digit, Nat.mod_add_div]
    exact ih

def readBits (X M p B : ℕ) (q : Point → ℕ) :=
  ∑ j ∈ range B, 2^j * (gate X M (fun z => digit (q z) j = 1)).factorization p

theorem readBits_eq {X M p B : ℕ} {z : Point} (hp : p.Prime)
    (hz : z ∈ annulus X) (hn : N z = p) (q : Point → ℕ) (hq : q z < 2^B) :
    readBits X M p B q = if p ∣ M then q z else 0 := by
  unfold readBits
  simp only [gate_factor _ _ _ hp,mask_at hp _ hz hn]
  by_cases h : p ∣ M
  · simp only [h,true_and,ite_true]
    have hd := digits (q z) B
    rw [Nat.div_eq_of_lt hq,mul_zero,add_zero] at hd
    refine Eq.trans (sum_congr rfl ?_) hd
    intro j _
    have he : (if digit (q z) j = 1 then 1 else 0) = digit (q z) j := by
      unfold digit
      split <;> omega
    rw [he]
  · simp [h]

theorem U_le (z : Point) : U z ≤ (N z)^2 := by
  exact Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)) _

theorem exact_read {X n : ℕ} {p : Nat.Primes} {z : Point}
    (hz : z ∈ annulus X) (hn : N z = p.val) (hrow : 2*n < p.val^2) :
    readBits X n.centralBinom p.val (Nat.log 2 ((2*X)^2) + 1) U =
      U z * n.centralBinom.factorization p.val := by
  have hu := (U_le z).trans (Nat.pow_le_pow_left (mem_annulus.mp hz).2.2 2)
  rw [readBits_eq p.property hz hn U (hu.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))]
  have hv : n.centralBinom.factorization p.val ≤ 1 := Nat.factorization_choose_le_one hrow
  simp only [p.property.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne']
  split
  · rw [show n.centralBinom.factorization p.val = 1 by omega, mul_one]
  · rw [show n.centralBinom.factorization p.val = 0 by omega, mul_zero]

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.complementary
#print axioms FieldTarget.LiuAverage.Angular.complementary_height
#print axioms FieldTarget.LiuAverage.Angular.readBits_eq
#print axioms FieldTarget.LiuAverage.Angular.exact_read
