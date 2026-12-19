import Std

/- S3 = rotations and reflections on three vertices, x ↦ a ± x (mod 3).
   Numerators of class probabilities and square masses scaled by six. -/
namespace S3Windows
abbrev G := Bool × Fin 3
def all : List G := [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]
def mul (g h : G) : G :=
  (g.1 != h.1, if g.1 then g.2 - h.2 else g.2 + h.2)
def inv (g : G) : G := (g.1, if g.1 then g.2 else -g.2)
def e : G := (false,0)
def parity (g : G) : Int := if g.1 then -1 else 1
def paint (g : G) : Int := if g.1 then 0 else if g.2 = 0 then -2 else 1
def roots (c : G) : Int := ((all.filter fun g => mul g g == c).length : Int)
def hits (g c : G) : Int :=
  ((all.filter fun h => mul (mul h g) (inv h) == c).length : Int)

theorem enumerate : (∀ g : G, g ∈ all) ∧ all.Nodup := by simp only [G, Prod.forall]; decide
theorem powered : ∀ g c : G, hits g c = 1 + parity g * parity c + paint g * paint c := by
  simp only [G, Prod.forall]; decide
theorem selector : ∀ g : G, 1 + parity g - 2 * paint g = if g = e then 6 else 0 := by
  simp only [G, Prod.forall]; decide
theorem square_counts : ∀ c : G, roots c = if c = e then 4 else if c.1 then 0 else 1 := by
  simp only [G, Prod.forall]; decide
theorem square_pairs : ∀ g h : G,
    roots (mul h (inv g)) = (if g.1 = h.1 then 1 else 0) + (if g = h then 3 else 0) := by
  simp only [G, Prod.forall]; decide
theorem row_sum : ∀ g : G, (all.map fun h => roots (mul h (inv g))).sum = 6 := by
  simp only [G, Prod.forall]; decide

#print axioms enumerate
#print axioms powered
#print axioms selector
#print axioms square_counts
#print axioms square_pairs
#print axioms row_sum
end S3Windows
