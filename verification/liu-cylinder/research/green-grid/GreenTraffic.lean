import GreenDeepSigns
import CylinderPrimePairArithmetic

/-! Exact movement of the live score, using the two nonzero trace classes.
At index n the upper edge takes in n and the lower edge releases n/2
only for even n. A green cut is taken before its own entry. -/
noncomputable section
namespace GreenTraffic
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWaveTransfer GreenQuaternionMark GreenDeepSigns
open scoped Classical

variable (P : PlaceChoices)

def turn (n : ℕ) : ℝ :=
  if (n.Prime ∧ n ≠ 23) ∧ decodedPrimeTrace P n = -1 then Real.log n else 0

def green (n : ℕ) : ℝ := if greenStep P n then 2 * Real.log n else 0

def exitAt (f : ℕ → ℝ) (n : ℕ) := if n % 2 = 0 then f (n/2) else 0

def up (n : ℕ) := turn P n + exitAt (green P) n
def down (n : ℕ) := green P n + exitAt (turn P) n

theorem classify (n : ℕ) :
    discriminant23PrimeLogWeight n = turn P n - green P n := by
  have tr : ∀ g : Equiv.Perm (Fin 3), s3StandardTrace g = -1 ∨
      s3StandardTrace g = 0 ∨ s3StandardTrace g = 2 := by decide +kernel
  have ht : decodedPrimeTrace P n = -1 ∨ decodedPrimeTrace P n = 0 ∨
      decodedPrimeTrace P n = 2 := tr _
  rw [← signedPrimeCoefficient_mul_log P n]
  by_cases hp : n.Prime ∧ n ≠ 23
  · rcases ht with h|h|h <;>
      norm_num [signedPrimeCoefficient,turn,green,greenStep,hp,h]
  · simp [signedPrimeCoefficient,turn,green,greenStep,hp]

theorem nonnegative (n : ℕ) : 0 ≤ up P n ∧ 0 ≤ down P n := by
  have ht (k : ℕ) : 0 ≤ turn P k := by
    unfold turn
    split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl
  have hg (k : ℕ) : 0 ≤ green P k := by
    unfold green
    split
    · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have he (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : 0 ≤ exitAt f n := by
    unfold exitAt
    split <;> first | exact hf _ | exact le_rfl
  exact ⟨add_nonneg (ht n) (he _ hg), add_nonneg (hg n) (he _ ht)⟩

private theorem single (n : ℕ) : Ico n (n+1) = {n} := by
  ext k
  rw [mem_Ico, mem_singleton]
  omega

theorem upper_edge (n : ℕ) : strip n ((n:ℝ)+1) = discriminant23PrimeLogWeight n := by
  rw [strip, ← Nat.cast_succ, Nat.ceil_natCast, Nat.ceil_natCast,
      single,sum_singleton]

theorem lower_edge (n : ℕ) :
    strip ((n:ℝ)/2) (((n:ℝ)+1)/2) = exitAt discriminant23PrimeLogWeight n := by
  have half (k : ℕ) : ⌈(k:ℝ)/2⌉₊ = (k+1)/2 := by
    have aux (i : ℕ) : ⌈(k:ℝ)/2⌉₊ ≤ i ↔ (k+1)/2 ≤ i := by
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      norm_cast
      omega
    exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)
  rw [strip, ← Nat.cast_succ, half, half, exitAt]
  split
  · rename_i he
    rw [show (n+1)/2 = n/2 by omega, show (n+1+1)/2 = n/2+1 by omega,
      single,sum_singleton]
  · rename_i he
    rw [show (n+1+1)/2 = (n+1)/2 by omega, Ico_self,sum_empty]

theorem step (n : ℕ) : increment n = up P n - down P n := by
  rw [increment,upper_edge,lower_edge,classify P,up,down]
  unfold exitAt
  split
  · rw [classify P]; ring
  · ring

def rise (a b : ℕ) := ∑ n ∈ Ico a b, up P n
def drop (a b : ℕ) := ∑ n ∈ Ico a b, down P n
def fall (a b : ℕ) := drop P a b - rise P a b

theorem movement {a b : ℕ} (hab : a ≤ b) :
    fall P a b = Y a - Y b := by
  have e := travel P hab
  rw [decode,decode] at e
  change Y b = Y a + ∑ n ∈ Ico a b, increment n at e
  simp_rw [step P, sum_sub_distrib] at e
  unfold fall drop rise
  linarith only [e]

theorem through {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    fall P a c = fall P a b + fall P b c := by
  rw [movement P (hab.trans hbc),movement P hab,movement P hbc]
  ring

theorem consecutive {p q : ℕ} (hp : greenStep P p) (hpq : p < q)
    (clear : ∀ n, p < n → n < q → ¬ greenStep P n) :
    fall P p q = 2 * Real.log p + (∑ n ∈ Ico p q, exitAt (turn P) n)
        - ((∑ n ∈ Ico p q, turn P n) + ∑ n ∈ Ico p q, exitAt (green P) n) := by
  have h : (∑ n ∈ Ico p q, green P n) = 2 * Real.log p := by
    rw [sum_eq_single_of_mem p (mem_Ico.mpr ⟨le_rfl,hpq⟩)]
    · exact ite_eq_left hp
    · intro n hn hne
      obtain ⟨hl,hr⟩ := mem_Ico.mp hn
      exact ite_eq_right (clear n (by omega) hr)
  simp only [fall,drop,rise,down,up,sum_add_distrib,h]

theorem marked {p q : ℕ} (hp : greenStep P p) (hq : greenStep P q) (hpq : p ≤ q) :
    (unmark (paint P q)).imI = (unmark (paint P p)).imI - fall P p q := by
  rw [(at_green P hq).2,(at_green P hp).2,movement P hpq]
  change Y q = Y p - (Y p - Y q)
  ring

theorem flip {i j : ℕ} (hij : i ≤ j) (hi : 0 < X i) (hj : X j < 0) :
    fall P (i+1) (j+1) = |X i| + |X j| := by
  rw [movement P (Nat.succ_le_succ hij),next_score,next_score,
    abs_of_pos hi,abs_of_neg hj,sub_eq_add_neg]

theorem deep_flip {u v : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hi : i ∈ retained u v) (hj : j ∈ retained u v) (hpos : 0 < X i) (hneg : X j < 0) :
    threshold u i + threshold u j < fall P (i+1) (j+1) := by
  rw [flip P hij hpos hneg]
  exact add_lt_add (mem_filter.mp hi).2 (mem_filter.mp hj).2

#print axioms classify
#print axioms nonnegative
#print axioms upper_edge
#print axioms lower_edge
#print axioms step
#print axioms movement
#print axioms through
#print axioms consecutive
#print axioms marked
#print axioms flip
#print axioms deep_flip
end GreenTraffic
