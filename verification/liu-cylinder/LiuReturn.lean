import LiuWindows
import LiuFrequency
import CylinderQuaternionCorners

/-! Add back the quotient reading removed by the relative translation matrix. -/
noncomputable section
namespace FieldTarget.LiuReturn
open MinimalCompositum PrimePairs PrimeHorn LiuPrime LiuDifference
open scoped Classical

def signed (P : PlaceChoices) (p : Nat.Primes) : ℝ :=
  8 * TurnReading.bit P p.val - 16 * (if LiuMarks.idslot = LiuMarks.mark P p then 1 else 0)

theorem split_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (p : Nat.Primes) :
    Split F p ↔ rationalPrimeSplitsCompletely F p.val :=
  (LiuCylinder.split_iff F p).symm.trans (RelativeSelector.splits_iff p)

theorem tag_read (P : PlaceChoices) (p : Nat.Primes) (h : 23 < p.val) :
    LiuAxes.tag Upper p = true ↔ LiuMarks.idslot = LiuMarks.mark P p := by
  simp only [LiuAxes.tag,decide_eq_true_eq,LiuMarks.split P p h]

theorem signed_eq (P : PlaceChoices) (p : Nat.Primes) (h : 23 < p.val) :
    signed P p = 8 * (if Split CommutatorField p then 1 else 0) -
      24 * (if Split Upper p then 1 else 0) := by
  simp only [signed,TurnReading.bit_split P p.property h,LiuMarks.split P p h,
    split_iff Upper,split_iff CommutatorField]
  ring

/-- With the logarithmic weight this is the exact signal integrated in LiuFrequency. -/
theorem dyadic (P : PlaceChoices) (p : Nat.Primes) (h : 23 < p.val) :
    signed P p * Real.log p.val = LiuFrequency.coefficient p.val := by
  have hg := TurnReading.good p.property h
  have ht := rationalPrimeSplitsCompletely_of_tower CommutatorField Upper p.property hg.2.1 hg.2.2
  rw [signed_eq P p h,split_iff Upper,split_iff CommutatorField,LiuFrequency.coefficient]
  by_cases hu : rationalPrimeSplitsCompletely Upper p.val
  · norm_num [hu,ht hu,p.property]
  · by_cases hb : rationalPrimeSplitsCompletely CommutatorField p.val <;>
      norm_num [hu,hb,p.property]

def relative (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ) :=
  ∑ p ∈ S, signed P p * a p

theorem signed_sum (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (hg : ∀ p ∈ S, 23 < p.val) :
    relative P S a = 8 * splitMass CommutatorField S a - 24 * splitMass Upper S a := by
  rw [relative,splitMass,splitMass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [signed_eq P p (hg p hp)]
  split_ifs <;> ring

/-- The retained diagonal, the quotient and the relative score suffice. -/
theorem restore (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (hg : ∀ p ∈ S, 23 < p.val) :
    discrepancy Upper S a =
      (total S a - 1) - theta/3 * (splitMass CommutatorField S a - 1/8) +
        theta/24 * relative P S a := by
  rw [signed_sum P S a hg,discrepancy,upper_finrank]
  push_cast
  ring

/-- Flexibility of the quaternion frame survives summation if decoded at each prime. -/
theorem transported (S : Finset ℕ) (b : ℕ → ℝ) (base J : ℕ → Quaternion ℝ)
    (hJ : ∀ p ∈ S, J p * J p = -1) :
    (∑ p ∈ S, ((base p + TwistPaint.twist p (b p) * J p) - base p) * (-J p)) =
      ClassReadout.packet S b :=
  Finset.sum_congr rfl fun p hp =>
    CylinderWindows.recorded_axis_recovers _ _ _ (hJ p hp)

theorem readers (P : PlaceChoices) :
    LiuWindows.QuaternionTest P ↔ LiuWindows.MatrixTest Upper :=
  (LiuWindows.quaternion_iff P).trans (LiuWindows.matrix_iff Upper).symm

end FieldTarget.LiuReturn
#print axioms FieldTarget.LiuReturn.dyadic
#print axioms FieldTarget.LiuReturn.restore
#print axioms FieldTarget.LiuReturn.transported
#print axioms FieldTarget.LiuReturn.readers
