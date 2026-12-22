import GreenAllSamples

/-! Summing over periodic offsets recovers one delayed difference, including
the initial cells where the observation time is truncated at zero. -/
noncomputable section
namespace GreenOffsetTurns
open Finset PrimeHorn FieldTarget GreenWaveCell GreenRankCarry GreenPreviousSigns
open GreenSampleDrift (sample)
open GreenSparseCylinder (grid)
open GreenSignTurns

theorem rotate (Q : ℕ) (_hQ : 0 < Q) (f : ℕ → ℝ) (k : ℕ) :
    ∑ a ∈ range Q, f ((k+a)%Q) = ∑ a ∈ range Q, f a := by
  induction k with
  | zero =>
    refine sum_congr rfl fun a ha => ?_
    rw [zero_add, Nat.mod_eq_of_lt (mem_range.mp ha)]
  | succ k ih =>
    have e := sum_range_sub (fun a => f ((k+a)%Q)) Q
    simp only [← Nat.add_assoc, Nat.add_mod_right, Nat.add_zero, sub_self,
      sum_sub_distrib] at e
    rw [← ih]
    simp_rw [show ∀ a : ℕ, k.succ+a = k+a+1 by intro a; omega]
    exact sub_eq_zero.mp e

theorem delays (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ) (k : ℕ) :
    ∑ a ∈ range Q, f (grid Q a k) = ∑ a ∈ range Q, f (k-a) :=
  rotate Q hQ (fun j => f (k-j)) k

theorem jumps (P : PlaceChoices) (Q : ℕ) (hQ : 0 < Q) (k : ℕ) :
    ∑ a ∈ range Q, jump (sample P (grid Q a)) k =
      label (paint P) (k+1-Q) - label (paint P) (k+1) := by
  let f := label (paint P)
  change (∑ a ∈ range Q, (f (grid Q a k) - f (grid Q a (k+1)))) =
    f (k+1-Q) - f (k+1)
  rw [sum_sub_distrib, delays Q hQ, delays Q hQ, ← sum_sub_distrib]
  have e := sum_range_sub (fun a => f (k+1-a)) Q
  simpa only [Nat.add_sub_add_right, Nat.sub_zero] using e

theorem response (P : PlaceChoices) (u v : ℝ) (Q : ℕ) (hQ : 0 < Q) (hv : u ≤ v) :
    ∑ a ∈ range Q, R u v (sample P (grid Q a)) =
      ∑ k ∈ s u v, GreenSignTurns.prefix u v (k+1) *
        (label (paint P) (k+1-Q) - label (paint P) (k+1)) := by
  simp_rw [fun a => by_parts u v (sample P (grid Q a)) hv]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← mul_sum, jumps P Q hQ k]

#print axioms rotate
#print axioms delays
#print axioms jumps
#print axioms response
end GreenOffsetTurns
