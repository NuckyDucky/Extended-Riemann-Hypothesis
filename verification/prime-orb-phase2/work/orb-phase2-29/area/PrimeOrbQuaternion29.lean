import PrimeOrbSignedArea29
import PaintPath

/-!
# Chronological quaternion strokes on the rational polygon

Conventions from QuaternionIntegration-v2, section 1, and the imported
FieldTarget.Spire.Second.planimeter. The increments go into j and k, in
walking order. The mixed entry in the two-mark jet is twice the quadratic
coefficient. The return chord changes only its scalar part.
-/
noncomputable section
namespace PrimeOrb.QuaternionArea
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open FieldTarget.Spire (H)
open FieldTarget.Spire.Second
open PrimeOrb.SignedArea
set_option maxHeartbeats 700000

def axis (x : Map.Plane) : H := ⟨0,0,x.1,x.2⟩

def ordered (a : List Map.Plane) : R := (a.map (stroke ∘ axis)).prod

/-- Direct sum of the pair products, earlier index on the left. -/
def integral : List Map.Plane → H
  | [] => 0
  | x::a => axis x * axis a.sum + integral a

theorem axis_zero : axis 0 = 0 := by
  apply Quaternion.ext <;> simp [axis]

theorem axis_add (x y : Map.Plane) : axis (x+y) = axis x + axis y := by
  apply Quaternion.ext <;> simp [axis]

theorem axis_sum (a : List Map.Plane) : axis a.sum = (a.map axis).sum := by
  induction a with
  | nil => exact axis_zero
  | cons x a ih => rw [List.sum_cons, axis_add, ih, List.map_cons, List.sum_cons]

theorem expansion (a : List Map.Plane) : ordered a = jet 1 (axis a.sum) (integral a) := by
  induction a with
  | nil => simp [ordered, integral, axis_zero, jet_one]
  | cons x a ih =>
    change stroke (axis x) * ordered a = _
    rw [ih, stroke_eq, jet_mul, List.sum_cons, axis_add, integral]
    simp only [mul_one, one_mul, add_zero]
    rw [add_comm (axis a.sum) (axis x), add_comm (integral a)]

private theorem path_peel (z : Path) (n : ℕ) :
    path z (n+1) = stroke (jump (z 0) (z 1)) * path (fun i => z (i+1)) n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path, ih, mul_assoc]
    conv => rhs; rw [path]

theorem to_path (o : Point) (a : List Map.Plane) :
    ordered a = path (vertex o a) a.length := by
  induction a generalizing o with
  | nil => rfl
  | cons x a ih =>
    change stroke (axis x) * ordered a = _
    rw [List.length_cons, path_peel, first, shift o x a 0, first, ih (o + lift x)]
    have j : jump o (o+lift x) = axis x := by
      apply Quaternion.ext <;> simp [jump,lift,axis]
    simp only [shift, j]

theorem open_coefficient (o : Point) (a : List Map.Plane) :
    integral a = openCoeff (vertex o a) a.length := by
  have e := to_path o a
  rw [expansion, open_path, jet_inj] at e
  exact e.2.2

theorem close_coefficient (o : Point) (a : List Map.Plane) :
    integral a + axis a.sum * (-axis a.sum) = coeff (vertex o a) a.length := by
  have e := planimeter (vertex o a) a.length
  rw [loop, ← to_path, expansion, FieldTarget.Spire.Second.append, jet_inj] at e
  have back : jump (vertex o a a.length) (vertex o a 0) = -axis a.sum := by
    rw [last, first]
    apply Quaternion.ext <;> simp [jump,lift,axis]
  rw [back] at e
  exact e.2.2

theorem scalar_open (o : Point) (a : List Map.Plane) :
    (integral a).re = energy (vertex o a) a.length / 2 -
      cost (vertex o a a.length) o := by
  rw [open_coefficient o, openCoeff, first]

theorem scalar_closed (o : Point) (a : List Map.Plane) :
    (integral a + axis a.sum * (-axis a.sum)).re = energy (vertex o a) a.length / 2 := by
  rw [close_coefficient o, coeff]

/-- The i-component is invariant under adding the return stroke. -/
theorem chord (o : Point) (a : List Map.Plane) :
    (integral a).imI = 2 * reading o a := by
  have e := congrArg QuaternionAlgebra.imI (close_coefficient o a)
  simpa [axis,coeff,reading,mul_comm] using e

theorem signed (a : List Map.Plane) :
    (integral a).imI = (Map.area a : ℝ) :=
  (chord 0 a).trans (bridge 0 a)

theorem mixed (o : Point) (a : List Map.Plane) :
    (ordered a).snd.snd.imI = (loop (vertex o a) a.length).snd.snd.imI ∧
    (ordered a).snd.snd.imI = Orientation.chordSum (vertex o a) a.length ∧
    (ordered a).snd.snd.imI = 2 * (Map.area a : ℝ) := by
  rw [expansion]
  change (integral a).imI + (integral a).imI = _ ∧
    (integral a).imI + (integral a).imI = _ ∧
    (integral a).imI + (integral a).imI = _
  rw [(readings (vertex o a) a.length).2.2, SignedArea.commutator, signed, ← bridge o]
  unfold reading
  exact ⟨by ring,by ring,by ring⟩

theorem orientation :
    (integral [(1,0),(0,1)]).imI = 1 ∧ (integral [(0,1),(1,0)]).imI = -1 := by
  rw [signed,signed]
  norm_num [Map.area,Map.wedge]

/-- A direct supplier for the exact rational closure statement. The
leading step is opposite to the whole tail, so its new product is real. -/
theorem close (x : Map.Plane) (a : List Map.Plane) (h : x + a.sum = 0) :
    Map.area (x::a) = Map.area a := by
  apply Rat.cast_injective (α := ℝ)
  rw [← signed, ← signed, integral, eq_neg_of_add_eq_zero_left h]
  simp [axis,mul_comm]

theorem graft (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) :
    Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  rw [close _ _ hc]
  exact substitute a b c ((eq_neg_of_add_eq_zero_right hc).trans hx.symm)

end PrimeOrb.QuaternionArea
end

#print axioms PrimeOrb.QuaternionArea.expansion
#print axioms PrimeOrb.QuaternionArea.to_path
#print axioms PrimeOrb.QuaternionArea.open_coefficient
#print axioms PrimeOrb.QuaternionArea.close_coefficient
#print axioms PrimeOrb.QuaternionArea.signed
#print axioms PrimeOrb.QuaternionArea.mixed
#print axioms PrimeOrb.QuaternionArea.orientation
#print axioms PrimeOrb.QuaternionArea.graft
