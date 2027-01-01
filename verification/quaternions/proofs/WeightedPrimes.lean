import CylinderPrimes

/-! Finite square completions with arbitrary real weights on the individual primes.
The coefficient b, the two signed differences and the eight-representation
indicator are the actual functions defined in CylinderPrimes. -/
noncomputable section
namespace PaintLaws.WeightedPrimes
open Finset PaintLaws.CylinderPrimes
open PrimeOrb.PairEnergy (square_expand)

variable (S : Finset ℕ) (g : ℕ → ℝ)

def P (R : ℕ → ℝ) : ℝ := ∑ p ∈ S, ∑ q ∈ S with q < p, g p * g q * R (p*q)
def B : ℝ := ∑ p ∈ S, g p * b p
def Bh : ℝ := ∑ p ∈ S, g p * b p * χ p
def D : ℝ := ∑ p ∈ S, (g p * b p)^2
def splitSum : ℝ := ∑ p ∈ S, g p * mark p
def splitDiag : ℝ := ∑ p ∈ S, g p ^ 2 * mark p

variable (hS : ∀ p ∈ S, Good p)
include hS

theorem pure : P S g R92 + D S g = (B S g)^2 := by
  unfold B D P
  rw [square_expand S (fun p => g p * b p), add_comm]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  rw [pure_pair (hS p hp) (hS q hq) hlt]
  ring

theorem twisted : 2 * (P S g R207 + D S g) = (B S g)^2 + (Bh S g)^2 := by
  have hd : (∑ p ∈ S, (g p * b p * χ p)^2) = D S g := by
    refine sum_congr rfl fun p _ => ?_
    rw [mul_pow, chi_sq, mul_one]
  have hoff : 2 * P S g R207 =
      (∑ p ∈ S, ∑ q ∈ S with q < p, 2 * (g p * b p) * (g q * b q)) +
      ∑ p ∈ S, ∑ q ∈ S with q < p, 2 * (g p * b p * χ p) * (g q * b q * χ q) := by
    unfold P
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq,hlt⟩ := mem_filter.mp hq
    rw [(both_pairs (hS p hp) (hS q hq) hlt).1]
    ring
  unfold B Bh
  rw [square_expand S (fun p => g p * b p),
      square_expand S (fun p => g p * b p * χ p), hd, mul_add, hoff]
  unfold D
  ring

theorem eight_pairs : 2 * P S g hit + splitDiag S g = (splitSum S g)^2 := by
  have hd : (∑ p ∈ S, (g p * mark p)^2) = splitDiag S g := by
    refine sum_congr rfl fun p _ => ?_
    rw [mul_pow]
    unfold mark
    split <;> norm_num
  unfold splitSum P
  rw [square_expand S (fun p => g p * mark p), hd, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  simp only [hit, eight_iff (hS p hp) (hS q hq) hlt]
  by_cases a : b p = 2 <;> by_cases c : b q = 2 <;> norm_num [mark,a,c] <;> ring

theorem regular : 72 * P S g hit + 36 * splitDiag S g = (6 * splitSum S g)^2 := by
  rw [mul_pow, ← eight_pairs S g hS]
  ring

theorem centered (J : ℝ) :
    (6 * splitSum S g - J)^2 =
      72 * P S g hit - 12 * J * splitSum S g + J^2 + 36 * splitDiag S g := by
  rw [sub_sq, ← regular S g hS]
  ring

#print axioms pure
#print axioms twisted
#print axioms eight_pairs
#print axioms regular
#print axioms centered
end PaintLaws.WeightedPrimes
