import Products23
import ParityForms
import PairEnergy

noncomputable section
namespace PaintLaws.CylinderPrimes
open ParityForms
open FieldTarget.CylinderThesis.Ellipse (reps shell)
open FieldTarget.CylinderThesis.Ellipse.Product (coeff)
open PrimeOrb.PairEnergy (pairSum)
open Finset

def b (p : ℕ) : ℝ := coeff true p
def χ (p : ℕ) : ℝ := if p % 3 = 1 then 1 else -1
def R92 (n : ℕ) : ℝ := (count A n : ℝ) - count B n
def R207 (n : ℕ) : ℝ := (count H n : ℝ) - count G n
def other207 (n : ℕ) : ℝ := (count A3 n : ℝ) - count B3 n
def Good (p : ℕ) := p.Prime ∧ 23 < p

variable {p q : ℕ}

theorem count0 (n : ℤ) :
    reps FieldTarget.CylinderThesis.Ellipse.A n = (count Q0 n : ℤ) := by
  rw [reps, Set.ncard_def, Set.encard, ENat.toNat_card]
  rfl

theorem count1 (n : ℤ) :
    reps FieldTarget.CylinderThesis.Ellipse.B n = (count Q1 n : ℤ) := by
  rw [reps, Set.ncard_def, Set.encard, ENat.toNat_card]
  rfl

theorem odd_int (hp : Good p) : Odd (p : ℤ) := by
  obtain ⟨h,t⟩ := hp
  obtain ⟨k,hk⟩ := h.odd_of_ne_two (by omega)
  exact ⟨k, by exact_mod_cast hk⟩

theorem cop (hp : Good p) (hq : Good q) (hlt : q < p) : p.Coprime q :=
  (Nat.coprime_primes hp.1 hq.1).mpr (ne_of_gt hlt)

theorem signed (hp : Good p) (hq : Good q) (hlt : q < p) :
    (count Q0 ↑(p*q : ℕ) : ℝ) - count Q1 ↑(p*q : ℕ) = 2 * b p * b q := by
  have h := Products23.signed hp.1 hq.1 (cop hp hq hlt)
  rw [count0, count1] at h
  simpa only [Int.cast_natCast, b] using h

theorem pure_pair (hp : Good p) (hq : Good q) (hlt : q < p) :
    R92 (p*q) = 2 * b p * b q := by
  have ho : Odd (↑(p*q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (odd_int hp).mul (odd_int hq)
  rw [R92, countA ho, countB ho, signed hp hq hlt]

theorem eight_iff (hp : Good p) (hq : Good q) (hlt : q < p) :
    count A ↑(p*q : ℕ) = 8 ↔ b p = 2 ∧ b q = 2 := by
  have ho : Odd (↑(p*q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (odd_int hp).mul (odd_int hq)
  rw [countA ho]
  have h := Products23.eight_iff hp.1 hq.1 (cop hp hq hlt) hp.2 hq.2
  rw [count0] at h
  norm_cast at h

theorem residue (hp : Good p) : p % 3 = 1 ∨ p % 3 = 2 := by
  obtain ⟨h,t⟩ := hp
  have hn : p % 3 ≠ 0 := fun he => by
    have hd := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  omega

theorem mask (hp : Good p) (hq : Good q) :
    ((↑(p*q : ℕ) : ℤ) % 3 = 1 ∧ χ p * χ q = 1) ∨
    ((↑(p*q : ℕ) : ℤ) % 3 = 2 ∧ χ p * χ q = -1) := by
  have hm := Nat.mul_mod p q 3
  rcases residue hp with a | a <;> rcases residue hq with c | c <;>
    rw [a,c] at hm <;> norm_num [χ,a,c] at hm ⊢ <;> omega

theorem both_pairs (hp : Good p) (hq : Good q) (hlt : q < p) :
    R207 (p*q) = b p * b q * (1 + χ p * χ q) ∧
    other207 (p*q) = b p * b q * (1 - χ p * χ q) := by
  unfold R207 other207
  rcases mask hp hq with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · rw [countH hr, countG hr, countA3_zero hr, countB3_zero hr, signed hp hq hlt, hs]
    push_cast
    constructor <;> ring
  · rw [countH_zero hr, countG_zero hr, countA3 hr, countB3 hr, signed hp hq hlt, hs]
    push_cast
    constructor <;> ring

theorem chi_sq (p : ℕ) : χ p ^ 2 = 1 := by
  unfold χ
  split <;> norm_num

variable (S : Finset ℕ) (hS : ∀ p ∈ S, Good p)
include hS

theorem pure :
    pairSum S R92 + (∑ p ∈ S, b p ^ 2) = (∑ p ∈ S, b p)^2 :=
  PrimeOrb.PairEnergy.pure S b R92 fun p hp q hq hlt => pure_pair (hS p hp) (hS q hq) hlt

theorem twisted :
    2 * (pairSum S R207 + ∑ p ∈ S, b p ^ 2) =
      (∑ p ∈ S, b p)^2 + (∑ p ∈ S, b p * χ p)^2 :=
  PrimeOrb.PairEnergy.twisted S b χ R207 (fun p _ => chi_sq p)
    fun p hp q hq hlt => (both_pairs (hS p hp) (hS q hq) hlt).1

omit hS in
def hit (n : ℕ) : ℝ := if count A n = 8 then 1 else 0

omit hS in
def mark (p : ℕ) : ℝ := if b p = 2 then 1 else 0

omit hS in
def s : ℝ := ∑ p ∈ S, mark p

theorem eight_pairs : 2 * pairSum S hit = s S * (s S - 1) := by
  have h := PrimeOrb.PairEnergy.pure S mark (fun n => 2 * hit n) (by
    intro p hp q hq hlt
    simp only [hit, eight_iff (hS p hp) (hS q hq) hlt]
    by_cases a : b p = 2 <;> by_cases c : b q = 2 <;> norm_num [mark,a,c])
  have hm (p : ℕ) : mark p ^ 2 = mark p := by
    unfold mark
    split <;> norm_num
  have hh : pairSum S (fun n => 2 * hit n) = 2 * pairSum S hit := by
    simp only [pairSum, mul_sum]
  rw [hh] at h
  simp only [hm] at h
  unfold s
  rw [mul_sub, mul_one, ← sq, ← h, add_sub_cancel_right]

#print axioms pure
#print axioms twisted
#print axioms both_pairs
#print axioms eight_iff
#print axioms eight_pairs
end PaintLaws.CylinderPrimes
