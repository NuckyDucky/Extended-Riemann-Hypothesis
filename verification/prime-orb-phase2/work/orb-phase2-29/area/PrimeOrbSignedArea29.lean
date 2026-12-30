import OrbPlanimeter
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk

/-!
# Polygonal area from rational increments and real vertices

The increment convention is Map.area of OpenAI math, Tensor/Diagonal/Disk
(Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1).
The edge and matrix conventions are CylinderPlanimeter and OrbPlanimeter.
No theorem from DiskBasic is needed.
-/
noncomputable section
namespace PrimeOrb.SignedArea
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open PrimeHorn.Planimeter PrimeOrb.Orientation
open Finset
set_option maxHeartbeats 600000

abbrev Point := ℝ × ℝ

def lift (x : Map.Plane) : Point := (x.1, x.2)

theorem lift_add (x y : Map.Plane) : lift (x + y) = lift x + lift y := by
  ext <;> simp [lift]

theorem wedge (x y : Map.Plane) :
    2 * edge (lift x) (lift y) = (Map.wedge x y : ℝ) := by
  simp only [lift, edge, Map.wedge]
  push_cast
  ring

theorem entry (x y : Map.Plane) :
    skew (lift x) (lift y) 0 1 = 2 * (Map.wedge x y : ℝ) := by
  rw [oriented, ← wedge]
  ring

/-- Vertices from partial sums of increments, continuing constantly after the end. -/
def vertex (o : Point) (a : List Map.Plane) (i : ℕ) :=
  o + lift ((a.take i).sum)

theorem first (o : Point) (a : List Map.Plane) : vertex o a 0 = o := by
  ext <;> simp [vertex,lift]

theorem last (o : Point) (a : List Map.Plane) :
    vertex o a a.length = o + lift a.sum := by simp [vertex]

theorem shift (o : Point) (x : Map.Plane) (a : List Map.Plane) (i : ℕ) :
    vertex o (x :: a) (i+1) = vertex (o + lift x) a i := by
  simp only [vertex, List.take_succ_cons, List.sum_cons, lift_add, add_assoc]

def reading (o : Point) (a : List Map.Plane) :=
  closedArea (vertex o a) a.length

private theorem triangulate (o p z : Point) :
    edge o (o+p) + edge (o+p+z) o = edge (o+p+z) (o+p) + edge p z := by
  simp [edge]
  ring

/-- The two different closing chords are essential for an open list of increments. -/
theorem peel (o : Point) (x : Map.Plane) (a : List Map.Plane) :
    reading o (x::a) = reading (o+lift x) a + edge (lift x) (lift a.sum) := by
  unfold reading closedArea
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [shift, first, last, zero_add]
  have h := triangulate o (lift x) (lift a.sum)
  linear_combination h

theorem bridge (o : Point) (a : List Map.Plane) :
    2 * reading o a = (Map.area a : ℝ) := by
  induction a generalizing o with
  | nil => simp [reading, closedArea, edge, Map.area, mul_comm]
  | cons x a ih =>
    rw [peel, mul_add, ih, wedge]
    change _ = ((Map.area a + Map.wedge x a.sum : ℚ) : ℝ)
    rw [Rat.cast_add]

theorem translate (o p : Point) (a : List Map.Plane) :
    reading o a = reading p a := by
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((bridge o a).trans (bridge p a).symm)

theorem commutator (o : Point) (a : List Map.Plane) :
    chordSum (vertex o a) a.length = 2 * (Map.area a : ℝ) := by
  rw [Orientation.closed, ← bridge o]
  unfold reading
  ring

/-- A closed leading increment contributes zero even with an arbitrary initial vertex. -/
theorem close (x : Map.Plane) (a : List Map.Plane) (h : x + a.sum = 0) :
    Map.area (x::a) = Map.area a := by
  have cancel : edge (lift x) (lift a.sum) = 0 := by
    rw [eq_neg_of_add_eq_zero_left h]
    simp [edge,lift]
    ring
  have he : reading 0 (x::a) = reading 0 a := by
    rw [peel, cancel, add_zero]
    exact translate _ _ _
  apply Rat.cast_injective (α := ℝ)
  rw [← bridge 0, ← bridge 0, he]

/-- Concatenation with the interface displacement retained. -/
theorem fold (a b : List Map.Plane) :
    Map.area (a ++ b) = Map.area a + Map.area b + Map.wedge a.sum b.sum := by
  induction a with
  | nil => simp [Map.area,Map.wedge]
  | cons x a ih =>
    rw [List.cons_append, Map.area, ih, Map.area, List.sum_cons, List.sum_append]
    simp only [Map.wedge, Prod.fst_add, Prod.snd_add]
    ring

theorem cut (a b : List Map.Plane) (h : a.sum + b.sum = 0) :
    Map.area (a ++ b) = Map.area a + Map.area b := by
  rw [fold, eq_neg_of_add_eq_zero_left h]
  simp [Map.wedge,mul_comm]

theorem rotate (a b : List Map.Plane) (h : a.sum + b.sum = 0) :
    Map.area (a ++ b) = Map.area (b ++ a) := by
  rw [cut a b h, cut b a ((add_comm ..).trans h), add_comm]

theorem reverse (a : List Map.Plane) : Map.area a.reverse = -Map.area a := by
  induction a with
  | nil => simp [Map.area]
  | cons x a ih =>
    rw [List.reverse_cons, fold, ih, List.sum_reverse, List.sum_singleton, Map.area, Map.area]
    simp [Map.area,Map.wedge]
    ring

/-- Substituting a path for one increment only adds its intrinsic area,
independently of the two surrounding lists. -/
theorem substitute (a b c : List Map.Plane) {x : Map.Plane} (hc : c.sum = x) :
    Map.area (a ++ x::b) + Map.area c = Map.area (a ++ c ++ b) := by
  rw [fold, Map.area, List.append_assoc, fold, fold c b,
      List.sum_cons, List.sum_append, hc]
  ac_rfl

/-- Same boundary contract as the private Patch.Network.Joint.area_subst. -/
theorem graft (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) :
    Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  rw [close _ _ hc]
  exact substitute a b c ((eq_neg_of_add_eq_zero_right hc).trans hx.symm)

/-- Collapsing many paths in one operation. No closure assumption on any piece. -/
theorem flatten (paths : List (List Map.Plane)) :
    Map.area paths.flatten =
      Map.area (paths.map List.sum) + (paths.map Map.area).sum := by
  induction paths with
  | nil => simp [Map.area]
  | cons a paths ih =>
    rw [List.flatten_cons, fold, ih, List.sum_flatten, List.map_cons, List.map_cons,
      List.sum_cons, Map.area]
    ring

end PrimeOrb.SignedArea
end

#print axioms PrimeOrb.SignedArea.entry
#print axioms PrimeOrb.SignedArea.bridge
#print axioms PrimeOrb.SignedArea.translate
#print axioms PrimeOrb.SignedArea.commutator
#print axioms PrimeOrb.SignedArea.close
#print axioms PrimeOrb.SignedArea.rotate
#print axioms PrimeOrb.SignedArea.reverse
#print axioms PrimeOrb.SignedArea.graft
#print axioms PrimeOrb.SignedArea.flatten
