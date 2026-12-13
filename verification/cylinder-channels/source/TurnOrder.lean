import PacketBridge

namespace CylinderBand.Order
open PrimeHorn FieldTarget FieldTarget.PrimePairs.TwistPaint
open FieldTarget.PrimePairs.TwistPaint.Tertiary
open Finset
open scoped Quaternion Classical
noncomputable section

/-- Resolve the image of slot zero in the step between consecutive paints.
Only turn weights will be sent through this tag. -/
def rightTag (P : PlaceChoices) (p : ℕ) : Bool :=
  decide (readStep (paintedPath (sexticStep P) p) (paintedPath (sexticStep P) (p+1)) 0 = 1)

theorem tag_step (P : PlaceChoices) (p : ℕ) :
    rightTag P p = decide (sexticStep P p 0 = 1) := by rw [rightTag,readStep_on_path]

/-- Actual signed direction difference in a selected part of the ordered path. -/
def skew (tag : ℕ → Bool) (S : Finset ℕ) (P : PlaceChoices) (r : ℕ) :=
  ∑ p ∈ S, if tag p then 2 * classWeight P r .turn p else -(2 * classWeight P r .turn p)

theorem split_turns (tag : ℕ → Bool) (S : Finset ℕ) (P : PlaceChoices) (r : ℕ) :
    let z := ∑ p ∈ S, classWeight P r .turn p
    let h := skew tag S P r
    z + h/2 = (∑ p ∈ S, if tag p then 2*classWeight P r .turn p else 0) ∧
    z - h/2 = ∑ p ∈ S, if tag p then 0 else 2*classWeight P r .turn p := by
  dsimp only [skew]
  rw [Finset.sum_div,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun p _ => ?_ <;> split <;> ring

def turnCost (a b c : ℝ) :=
  2 * sqSize (paint3 a b c - paint R (paint3 a b c))

theorem turn_split (a b c : ℝ) :
    turnCost a b c - 3*(a-b)^2 = (a+b-2*c)^2 := by
  rw [turnCost,imbalance]
  ring

/-- The four real inputs are the three centered normalized class masses,
then the signed difference of the two raw turn masses. -/
def corrected (i s t h : ℝ) :=
  ((i+3*s+2*t)^2 + (i-3*s+2*t)^2 + turnCost (t+h/2) (t-h/2) i - 3*h^2)/6

theorem corrected_eq (i s t h : ℝ) : corrected i s t h = i^2 + 3*s^2 + 2*t^2 := by
  rw [corrected,turnCost,imbalance]
  ring

theorem correction_exact (i s t h : ℝ) :
    ((i+3*s+2*t)^2 + (i-3*s+2*t)^2 + turnCost (t+h/2) (t-h/2) i)/6 =
    corrected i s t h + h^2/2 := by unfold corrected; ring

def residues : Finset ℕ := {1,5,7,11}
def norm2 (f : Label → ℝ) := ∑ i ∈ labels, size i * (f i)^2
def rotors (f : Label → ℝ) (h : ℕ → ℝ) :=
  ∑ r ∈ residues, corrected (f (r,.identity)) (f (r,.swap)) (f (r,.turn)) (h r)

theorem rotors_eq (f : Label → ℝ) (h : ℕ → ℝ) : rotors f h = norm2 f := by
  unfold rotors norm2 labels residues
  rw [Finset.sum_product]
  refine sum_congr rfl fun r _ => ?_
  rw [corrected_eq]
  simp [size, Kind.size, Finset.sum_insert, Finset.sum_singleton,add_assoc]

/-- A local group with both turn directions, one identity, and three swaps,
all at common mass m, changes none of the centered readings when the
local per-element baseline advances by m. -/
def localScore (a b c d base : ℝ) :=
  corrected (c-base) (d/3-base) ((a+b)/2-base) (a-b)

theorem balanced_group (a b c d base m : ℝ) :
    localScore (a+m) (b+m) (c+m) (d+3*m) (base+m) = localScore a b c d base := by
  simp only [localScore,corrected_eq]
  ring

/-- The direction correction is essential even on paths with no trace discrepancy. -/
theorem skew_only (m : ℝ) :
    turnCost (2*m) 0 m = 12*m^2 ∧ turnCost m m m = 0 ∧
    localScore (2*m) 0 m (3*m) m = 0 := by
  simp only [turnCost,imbalance,localScore,corrected_eq]
  constructor
  · ring
  constructor <;> ring

end
end CylinderBand.Order
#print axioms CylinderBand.Order.tag_step
#print axioms CylinderBand.Order.split_turns
#print axioms CylinderBand.Order.turn_split
#print axioms CylinderBand.Order.corrected_eq
#print axioms CylinderBand.Order.correction_exact
#print axioms CylinderBand.Order.rotors_eq
#print axioms CylinderBand.Order.balanced_group
#print axioms CylinderBand.Order.skew_only
