import LiuFinalSlots
import LiuTriplet

/-! Apply the original corner marks to the exact p. 138 test after slot 25.
The signed difference is read on a proposed tail, using its digit values. -/
noncomputable section
namespace LiuFinalSlots
open PrimeHorn.InnerPaint PrimeHorn.InnerPaint.Between LiuFullCounts LiuFiveComplete

def total (t : Triple) := t.1 + t.2.1 + t.2.2

def corners (t : Triple) := Triplet.paint t.1 t.2.1 t.2.2

def contrast (t : Triple) := (fwd (corners t) - rev (corners t)).imK

theorem corner_coordinates (a b c : ℤ) :
    corners (a,b,c) = ⟨0,a-c,b-a,b-c⟩ :=
  Triplet.coordinates a b c

/-- The two orders give precisely the missing contrast against the first corner. -/
theorem contrast_eq (t : Triple) :
    contrast t = 36 * (t.2.1 + t.2.2 - 2*t.1) := by
  obtain ⟨a,b,c⟩ := t
  rw [contrast, difference, corner_coordinates]
  change 36 * ((b-a) - (a-c)) = 36 * (b+c-2*a)
  ring

/-- The first component of the early triplet decoder suffices here. -/
theorem contrast_from_reading (t : Triple) :
    contrast t = -36 * ((Triplet.read3 (total t) (corners t)).1 - total t) := by
  obtain ⟨a,b,c⟩ := t
  rw [contrast_eq]
  change 36 * (b+c-2*a) = -36 * ((Triplet.read3 (a+b+c) (Triplet.paint a b c)).1 - (a+b+c))
  rw [Triplet.recover]
  dsimp
  ring

theorem tail_score (t : Triple) :
    144 * total t + 108 - contrast t = 108 * (2*t.1 + t.2.1 + t.2.2 + 1) := by
  rw [contrast_eq, total]
  ring

theorem tail_iff {t : Triple} {u : Ending} (ht : t ∈ triples) (hu : u ∈ endings) :
    Completion rows initial (vector t u) ↔ |144 * total t + 108 - contrast t| ≤ 432 := by
  rw [criterion ht hu, tail_score, abs_mul]
  norm_num
  omega

/-- Only a total of three needs the sign of the intervening reading. -/
theorem one_sign {t : Triple} {u : Ending} (ht : t ∈ triples) (hu : u ∈ endings) :
    Completion rows initial (vector t u) ↔
      total t ∈ ([-3,-1,1] : List ℤ) ∨ (total t = 3 ∧ 0 < contrast t) := by
  have h : ∀ a ∈ triples, |2*a.1 + a.2.1 + a.2.2 + 1| ≤ 4 ↔
      total a ∈ ([-3,-1,1] : List ℤ) ∨
      (total a = 3 ∧ 0 < 36 * (a.2.1 + a.2.2 - 2*a.1)) := by decide +kernel
  rw [criterion ht hu, contrast_eq]
  exact h t ht

/-- Either reading alone can be identical on two opposite decisions. -/
theorem separate_collisions :
    (total (0,1,2) = total (2,1,0) ∧
      accepts (0,1,2) = true ∧ accepts (2,1,0) = false) ∧
    (corners (-2,-1,-2) = corners (0,1,0) ∧
      accepts (-2,-1,-2) = false ∧ accepts (0,1,0) = true) := by
  rw [corner_coordinates, corner_coordinates]
  exact ⟨by decide, rfl, by decide⟩

end LiuFinalSlots
end
#print axioms LiuFinalSlots.contrast_eq
#print axioms LiuFinalSlots.contrast_from_reading
#print axioms LiuFinalSlots.tail_iff
#print axioms LiuFinalSlots.one_sign
#print axioms LiuFinalSlots.separate_collisions
