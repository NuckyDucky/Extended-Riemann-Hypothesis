import GreenLivePrice

/-! A true run occupies [a,b). Its two transitions enter the live response
at indices a and b, hence use prefix readings at a+1 and b+1. -/
noncomputable section
namespace GreenWordOrder
open Finset PrimeHorn FieldTarget GreenWaveCell GreenRankCarry GreenPreviousSigns
open GreenSignTurns GreenPrimeTest

variable (P : PlaceChoices) (u v : ℝ)

def c (k : ℕ) := m u v k * |witness u v k|
abbrev C := GreenSignTurns.prefix u v

theorem live (k : ℕ) : label (paint P) (k+1) = orient k := by
  rw [live_label, next_score, orient]

theorem step {k : ℕ} (hk : ⌊Real.exp u⌋₊ ≤ k) :
    orient k * (C u v (k+1) - C u v k) = c u v k := by
  unfold C GreenSignTurns.prefix c
  rw [← sum_Ico_consecutive _ hk (Nat.le_succ k), show Ico k k.succ = {k} by
    ext i
    simp only [mem_Ico, mem_singleton]
    omega, sum_singleton,
    GreenSignEnvelope.signed]
  ring

variable {a b : ℕ} {σ : ℝ}

theorem run (ha : ⌊Real.exp u⌋₊ ≤ a) (hab : a < b)
    (hs : ∀ k ∈ Ico a b, orient k = σ) :
    2*σ*(C u v b - C u v a) = 2*∑ k ∈ Ico a b, c u v k := by
  unfold C GreenSignTurns.prefix
  rw [← sum_Ico_consecutive _ ha hab.le, add_sub_cancel_left, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [c, GreenSignEnvelope.signed, hs k hk]
  ring

theorem live_pair (ha : a ∈ s u v) (hb : b ∈ s u v) (hab : a < b)
    (hs : ∀ k ∈ Ico a b, orient k = σ)
    (hl : orient (a-1) = -σ) (hr : orient b = -σ) :
    C u v (a+1) * jump (paint P) a + C u v (b+1) * jump (paint P) b =
      2*((∑ k ∈ Ico a b, c u v k) - c u v a - c u v b) := by
  have ha' := (mem_Ico.mp ha).1
  have hb' := (mem_Ico.mp hb).1
  have ap : 1 ≤ a := by
    by_contra hn
    have h : a = 0 := by omega
    rw [h, Nat.zero_sub] at hl
    have hh := hs a (mem_Ico.mpr ⟨le_rfl,hab⟩)
    rw [h] at hh
    have hzero : orient 0 = 0 := by linarith only [hh,hl]
    unfold orient at hzero
    split at hzero <;> norm_num at hzero
  have prev (k : ℕ) (hk : 1 ≤ k) : label (paint P) k = orient (k-1) := by
    simpa only [Nat.sub_add_cancel hk] using live P (k-1)
  have h₁ := hs a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have h₂ := hs (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have ea := step u v ha'
  have eb := step u v hb'
  rw [h₁] at ea
  rw [hr] at eb
  rw [jump, jump, live, live, prev a ap, prev b (by omega), hl, h₂, h₁, hr]
  linear_combination run u v ha' hab hs - 2*ea - 2*eb

/-- Abstract four-cell words of unit mass, with the prior label fixed at +1.
The second entry is the centered response to the one-cell delayed word. -/
def word (x : Fin 4 → ℝ) : ℝ × ℝ :=
  let D := ∑ i, x i
  let r : Fin 4 → ℝ := ![1,x 0,x 1,x 2]
  ((4-|D|)/2, ∑ i, x i * (r i - (∑ j, r j)/4))

theorem examples : word ![1,1,-1,-1] = (2,2) ∧ word ![1,-1,1,-1] = (2,-2) := by
  norm_num [word, Fin.sum_univ_succ]

#print axioms live
#print axioms step
#print axioms run
#print axioms live_pair
#print axioms examples
end GreenWordOrder
