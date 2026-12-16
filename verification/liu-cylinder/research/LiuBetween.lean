import CylinderCornerInteraction
import LiuThirty
/-! The two slot labels are chosen by us. They are not Artin characters.
Insertion uses the old cylinder marks and exact integer quaternions. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Between

def fwd (q : Quaternion ℤ) := interaction .turn * q * interaction .reverseTurn
def rev (q : Quaternion ℤ) := interaction .reverseTurn * q * interaction .turn

theorem difference (q : Quaternion ℤ) :
    fwd q - rev q = ⟨0,36*(q.imJ + q.imK),-36*(q.imI + q.imK),36*(q.imJ-q.imI)⟩ := by
  unfold fwd rev
  rw [interaction_table.2.1,interaction_table.2.2.1]
  apply Quaternion.ext <;> simp <;> ring

theorem invisible_iff (q : Quaternion ℤ) :
    fwd q = rev q ↔ q.imI = q.imJ ∧ q.imK = -q.imI := by
  rw [← sub_eq_zero, difference]
  constructor
  · intro h
    have a := congrArg (fun z : Quaternion ℤ => z.imI) h
    have b := congrArg (fun z : Quaternion ℤ => z.imJ) h
    change 36*(q.imJ+q.imK) = 0 at a
    change -36*(q.imI+q.imK) = 0 at b
    omega
  · rintro ⟨a,b⟩
    apply Quaternion.ext <;> simp [b,← a]

theorem every_interaction_blind (m : Move) :
    fwd (interaction m) = rev (interaction m) :=
  (invisible_iff _).mpr (interaction_normal_line m)

theorem unmarked : fwd 1 = 36 ∧ rev 1 = 36 := by
  unfold fwd rev
  rw [interaction_table.2.1,interaction_table.2.2.1]
  exact ⟨rfl,rfl⟩

local instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℤ a = Quaternion.equivProd ℤ b)
    (Quaternion.equivProd ℤ).injective.eq_iff

theorem three_marks : ∀ i : Fin 3,
    fwd (marks i) = 36 * marks (i+2) ∧
    rev (marks i) = 36 * marks (i+1) ∧ fwd (marks i) ≠ rev (marks i) := by
  decide +kernel

/-- Read two independently weighted paths with the same inserted mark. -/
def weighted (x y : ℤ) : Quaternion ℤ :=
  (x : Quaternion ℤ) * fwd (marks 0) + (y : Quaternion ℤ) * rev (marks 0)

theorem decode (x y : ℤ) :
    weighted x y = ⟨0,-36*x,36*y,36*(y-x)⟩ := by
  unfold weighted
  rw [(three_marks 0).1,(three_marks 0).2.1]
  change (x : Quaternion ℤ) * (⟨0,-36,0,-36⟩ : Quaternion ℤ) +
      (y : Quaternion ℤ) * (⟨0,0,36,36⟩ : Quaternion ℤ) = _
  apply Quaternion.ext <;> simp <;> ring

theorem injective (x y a b : ℤ) : weighted x y = weighted a b ↔ x=a ∧ y=b := by
  rw [decode,decode]
  constructor
  · intro h
    have u := congrArg (fun z : Quaternion ℤ => z.imI) h
    have v := congrArg (fun z : Quaternion ℤ => z.imJ) h
    change -36*x = -36*a at u
    change 36*y = 36*b at v
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The old, directly painted sum and the inserted reading carry the
same signed difference in different components. -/
theorem direct (x y : ℤ) :
    (weighted x y).imK = -12 * ((x : Quaternion ℤ)*interaction .turn +
       (y : Quaternion ℤ)*interaction .reverseTurn).imI := by
  rw [decode,interaction_table.2.1,interaction_table.2.2.1]
  simp
  ring

/-- Exact residuals at slots 8 and 9 after removing all other terms.
The printed tests give intervals, not the exact residuals. -/
def colA (x y : ℤ) := 2955138674*x+2835116588*y
def colB (x y : ℤ) := 1218051922*x+1161231136*y
theorem from_columns (x y : ℤ) :
    (-21720169660928472 : ℤ)*(weighted x y).imK =
      36*((2955138674+2835116588)*colB x y-(1218051922+1161231136)*colA x y) := by
  rw [decode]
  change _ * (36*(y-x)) = _
  unfold colA colB
  ring

def score (l : List ℤ) := (weighted (l[0]?.getD 0) (l[1]?.getD 0)).imK
theorem allocation :
    ((LiuAllocation.scan true true).2.map Prod.fst).map (fun d => score (d.drop 7)) =
      [144,0,-144] ∧ (LiuThirty.choices 17).map score = [0] := by
  rw [LiuAllocation.two_rows.2,LiuThirty.seventeen]
  norm_num [score,decode]
end PrimeHorn.InnerPaint.Between
end
#print axioms PrimeHorn.InnerPaint.Between.invisible_iff
#print axioms PrimeHorn.InnerPaint.Between.every_interaction_blind
#print axioms PrimeHorn.InnerPaint.Between.three_marks
#print axioms PrimeHorn.InnerPaint.Between.injective
#print axioms PrimeHorn.InnerPaint.Between.direct
#print axioms PrimeHorn.InnerPaint.Between.from_columns
#print axioms PrimeHorn.InnerPaint.Between.allocation
