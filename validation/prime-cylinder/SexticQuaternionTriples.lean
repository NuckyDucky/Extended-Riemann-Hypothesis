import PrimeHornFrobeniusCountBound
import PrimeHornAllRanks

namespace PrimeHorn.Triples
noncomputable section
open Finset FieldTarget
open SuperZetaResearch.LiuComparison
open scoped Classical

/-- One green and two three-cycles, in their actual order on the prime axis. -/
structure Trio (P : PlaceChoices) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a < b
  bc : b < c
  weights :
    (signedPrimeCoefficient P a = -2 ∧ signedPrimeCoefficient P b = 1 ∧ signedPrimeCoefficient P c = 1) ∨
    (signedPrimeCoefficient P a = 1 ∧ signedPrimeCoefficient P b = -2 ∧ signedPrimeCoefficient P c = 1) ∨
    (signedPrimeCoefficient P a = 1 ∧ signedPrimeCoefficient P b = 1 ∧ signedPrimeCoefficient P c = -2)

/-- Read three separately addressed steps, including the direction of each cycle. -/
theorem three_mark_recovery (P : PlaceChoices) (a b c : ℕ) :
    let step := sexticStep P
    let q := paintedPath step
    (readStep (q a) (q (a+1)), readStep (q b) (q (b+1)), readStep (q c) (q (c+1))) =
      (step a, step b, step c) := by simp [readStep_on_path]

variable {P : PlaceChoices}

theorem Trio.balance (t : Trio P) :
    signedPrimeCoefficient P t.a + signedPrimeCoefficient P t.b + signedPrimeCoefficient P t.c = 0 := by
  rcases t.weights with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;> norm_num [ha,hb,hc]

/-- Signed mass strictly before n. Between the second and third entries it
equals the negative of the last entry. -/
def Trio.running (t : Trio P) (n : ℕ) : ℝ :=
  if n ≤ t.a then 0 else if n ≤ t.b then signedPrimeCoefficient P t.a
  else if n ≤ t.c then -signedPrimeCoefficient P t.c else 0

theorem Trio.running_step (t : Trio P) (n : ℕ) :
    t.running (n+1) - t.running n =
      if n = t.a ∨ n = t.b ∨ n = t.c then signedPrimeCoefficient P n else 0 := by
  have hab := t.ab
  have hbc := t.bc
  have bal := t.balance
  by_cases ha : n = t.a
  · subst n
    simp [Trio.running, show t.a+1 ≤ t.b by omega]
  by_cases hb : n = t.b
  · subst n
    simp [Trio.running, show ¬t.b+1 ≤ t.a by omega, show ¬t.b ≤ t.a by omega,
      show t.b+1 ≤ t.c by omega]
    linarith
  by_cases hc : n = t.c
  · subst n
    simp [Trio.running, show ¬t.c+1 ≤ t.a by omega, show ¬t.c+1 ≤ t.b by omega,
      show ¬t.c ≤ t.a by omega, show ¬t.c ≤ t.b by omega]
  simp [Trio.running, ha, hb, hc, show (n+1 ≤ t.a) ↔ n ≤ t.a by omega,
    show (n+1 ≤ t.b) ↔ n ≤ t.b by omega, show (n+1 ≤ t.c) ↔ n ≤ t.c by omega]

theorem Trio.running_bound (t : Trio P) (n : ℕ) : |t.running n| ≤ 2 := by
  unfold Trio.running
  rcases t.weights with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;> split_ifs <;> norm_num [ha,hc]

variable {ι : Type*}
def runningSum (s : Finset ι) (t : ι → Trio P) (n : ℕ) : ℝ :=
  ∑ i ∈ s, (t i).running n

def depth (s : Finset ι) (t : ι → Trio P) (n : ℕ) : ℕ :=
  (s.filter (fun i => (t i).a < n ∧ n ≤ (t i).c)).card

def Separated (s : Finset ι) (t : ι → Trio P) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (t i).c < (t j).a ∨ (t j).c < (t i).a

theorem runningSum_step (s : Finset ι) (t : ι → Trio P) (n : ℕ) :
    runningSum s t (n+1) - runningSum s t n =
      ∑ i ∈ s, if n = (t i).a ∨ n = (t i).b ∨ n = (t i).c then signedPrimeCoefficient P n else 0 := by
  rw [runningSum, runningSum, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => (t i).running_step n)

theorem runningSum_bound (s : Finset ι) (t : ι → Trio P) (n : ℕ) :
    |runningSum s t n| ≤ (depth s t n : ℝ)*2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, if (t i).a < n ∧ n ≤ (t i).c then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      split_ifs with h
      · exact (t i).running_bound n
      · have hb := (t i).bc
        by_cases ha : n ≤ (t i).a
        · simp [Trio.running, ha]
        · have hc : ¬ n ≤ (t i).c := by omega
          have hnb : ¬ n ≤ (t i).b := by omega
          simp [Trio.running,ha,hnb,hc]
    _ = _ := by rw [← sum_filter]; simp [depth]

theorem separated_depth (s : Finset ι) (t : ι → Trio P) (hs : Separated s t) (n : ℕ) :
    depth s t n ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨his,hia,hic⟩ := mem_filter.mp hi
  obtain ⟨hjs,hja,hjc⟩ := mem_filter.mp hj
  by_contra hne
  rcases hs i his j hjs hne with h | h <;> omega

/-- Three adjacent blocks can have opposite signed nets. The four endpoints
can be taken at any four successive green primes. -/
theorem three_block_join (P : PlaceChoices) (t : ℕ → ℝ) (ht : Monotone t)
    (h0 : 0 ≤ t 0) (N : ℕ) (hN : Real.exp (t 3) < (N:ℝ)) :
    let d := fun j : ℕ => paintedBlockNet (paintedPath (sexticStep P)) N (t j) (t (j+1))
    min (posBlock (t 0) (t 3)) (negBlock (t 0) (t 3)) =
      (∑ j ∈ range 3, min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) +
      (|d 0|+|d 1|+|d 2|-|d 0+d 1+d 2|)/2 := by
  rw [sextic_partition_min_eq P t ht h0 3 N hN, joinCost_eq_variation]
  simp [sum_range_succ]

end
end PrimeHorn.Triples

#print axioms PrimeHorn.Triples.three_mark_recovery
#print axioms PrimeHorn.Triples.Trio.running_step
#print axioms PrimeHorn.Triples.runningSum_step
#print axioms PrimeHorn.Triples.runningSum_bound
#print axioms PrimeHorn.Triples.separated_depth
#print axioms PrimeHorn.Triples.three_block_join
