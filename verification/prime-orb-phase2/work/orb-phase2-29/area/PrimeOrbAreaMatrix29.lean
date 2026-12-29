import PrimeOrbSignedArea29

/-!
# Linear covariance and deleting empty steps

These are supplemental inputs to the wider comparison. The conventions are
those of OpenAI math, Tensor/Diagonal/Disk. No import of DiskBasic is needed.
-/
noncomputable section
namespace PrimeOrb.SignedArea
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
set_option maxHeartbeats 450000

def linear (a b c d : ℚ) (x : Map.Plane) : Map.Plane :=
  (a*x.1 + b*x.2, c*x.1 + d*x.2)

theorem linear_sum (a b c d : ℚ) (l : List Map.Plane) :
    (l.map (linear a b c d)).sum = linear a b c d l.sum := by
  induction l with
  | nil => ext <;> simp [linear]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    ext <;> simp [linear] <;> ring

theorem covariant (a b c d : ℚ) (l : List Map.Plane) :
    Map.area (l.map (linear a b c d)) = (a*d-b*c)*Map.area l := by
  induction l with
  | nil => simp [Map.area]
  | cons x l ih =>
    rw [List.map_cons, Map.area, Map.area, ih, linear_sum]
    simp only [linear, Map.wedge]
    ring

theorem negative (l : List Map.Plane) : Map.area (l.map (-·)) = Map.area l := by
  have he : linear (-1) 0 0 (-1) = (-·) := by
    funext x
    ext <;> simp [linear]
  simpa [he] using covariant (-1) 0 0 (-1) l

theorem zeroWedge (x : Map.Plane) : Map.wedge x 0 = 0 := by simp [Map.wedge]
theorem step (x : Map.Plane) (a : List Map.Plane) :
    Map.area (x::a) = Map.area a + Map.wedge x a.sum := rfl
theorem single (x : Map.Plane) : Map.area [x] = 0 := by simp [Map.area,Map.wedge]
theorem prepend (a : List Map.Plane) : Map.area (0::a) = Map.area a := by simp [step,Map.wedge]
theorem append (a : List Map.Plane) : Map.area (a ++ [0]) = Map.area a := by
  simp [fold, single, zeroWedge]
theorem zeros (n : ℕ) : Map.area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, prepend, ih]

/-- The retained steps are one-edge paths. All deleted steps become empty paths. -/
theorem mask {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Map.Plane) :
    Map.area (l.map (fun a => if p a then f a else 0)) =
      Map.area ((l.filter (p ·)).map f) := by
  let pieces (a : α) := if p a then [f a] else []
  have collapse : (l.map pieces).flatten = (l.filter (p ·)).map f := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.flatten_cons, ih]
      by_cases h : p x <;> simp [pieces, h]
  have disp : List.sum ∘ pieces = fun a => if p a then f a else 0 := by
    funext x
    by_cases h : p x <;> simp [pieces,h]
  have small : Map.area ∘ pieces = fun _ => 0 := by
    funext x
    by_cases h : p x <;> simp [pieces,h,Map.area,Map.wedge]
  rw [← collapse, flatten, List.map_map, List.map_map, disp, small]
  simp

end PrimeOrb.SignedArea
end

#print axioms PrimeOrb.SignedArea.covariant
#print axioms PrimeOrb.SignedArea.negative
#print axioms PrimeOrb.SignedArea.mask
