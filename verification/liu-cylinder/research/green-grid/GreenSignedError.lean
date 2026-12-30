import GreenSquareTower
import GreenFoldBudget
import GreenFoldPaint
import GreenFoldBlocks
import GreenFoldReversal

/-! A magnitude and a direction from the same marked square.
Every cell can have a different finite depth. -/
noncomputable section
namespace GreenSignedError
open PrimeHorn PrimeHorn.AllRanks FieldTarget SuperZetaResearch.LiuComparison
open GreenSquareTower GreenFoldPaint GreenShift GreenWaveCell GreenFoldBudget
open FieldTarget.Spire.Second (jet jet_mul I)
open FieldTarget.Spire.Recursive (tag tag_mul)
abbrev H := Quaternion ℝ

theorem hamilton_tag (t : H) : (tag t I)^2 = tag t (-1) := by
  have hi : I*I = -1 := by apply Quaternion.ext <;> norm_num [I]
  rw [sq, ← tag_mul, hi]

theorem shifted_square (p : H) :
    (jet p 1 0)^2 = jet (p^2) (p+p) 1 := by
  rw [sq, jet_mul, sq]
  simp

/-- Carry the first marked square through n further complete squarings. -/
abbrev Layer (n : ℕ) := Tower (DualNumber H) n

def layer (x : ℝ) (n : ℕ) : Layer n := encode (markedSquare (q x)) n

def raw {n : ℕ} (L : Layer n) := decode (DualNumber H) n L
def radius {n : ℕ} (L : Layer n) := Real.sqrt (-(raw L).fst.re)
def signed {n : ℕ} (L : Layer n) := (raw L).snd.imK / FieldTarget.CylinderThesis.Triad.s
def orient {n : ℕ} (L : Layer n) : ℝ := if signed L < 0 then -1 else 1
def restore {n : ℕ} (L : Layer n) := orient L * radius L

theorem first (x : ℝ) (n : ℕ) :
    raw (layer x n) = (⟨-(↑(x^2) : H), q x + q x⟩ : DualNumber H) := by
  rw [raw, layer, roundtrip, square_pair, square]

theorem read_radius (x : ℝ) (n : ℕ) : radius (layer x n) = |x| := by
  rw [radius, first]
  change Real.sqrt (- -(x^2)) = |x|
  rw [neg_neg, Real.sqrt_sq_eq_abs]

theorem read_signed (x : ℝ) (n : ℕ) : signed (layer x n) = x := by
  rw [signed, first]
  change ((q x).imK + (q x).imK) / _ = _
  rw [← two_mul, read_k]

theorem restore_eq (x : ℝ) (n : ℕ) : restore (layer x n) = x := by
  rw [restore, orient, read_signed, read_radius]
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (not_lt.mp h), one_mul]

/-- The second term corrects an orientation change. At zero the radius
vanishes so the choice of its orientation has no effect on reconstruction. -/
def delta {m n : ℕ} (L : Layer m) (R : Layer n) :=
  orient L * (radius L - radius R) + (orient L - orient R) * radius R

theorem exact_delta (x y : ℝ) (m n : ℕ) :
    delta (layer x m) (layer y n) = x-y := by
  rw [delta]
  have l := restore_eq x m
  have r := restore_eq y n
  unfold restore at l r
  linear_combination l - r

theorem missed (x y : ℝ) (m n : ℕ) :
    |delta (layer x m) (layer y n)| =
      |radius (layer x m) - radius (layer y n)| + 2*GreenJoin.fee x y := by
  rw [exact_delta, read_radius, read_radius]
  linarith only [GreenFoldReversal.distance x y]

theorem shift_error (u t : ℝ) (m n : ℕ) :
    delta (layer (exactTraceReading (u+t)) m) (layer (rho t * exactTraceReading u) n) =
    rho t * Real.exp (-u/2) *
      ((∑ p ∈ active (u+t) \ active u, discriminant23PrimeLogWeight p) -
       ∑ p ∈ active u \ active (u+t), discriminant23PrimeLogWeight p) := by
  rw [exact_delta, GreenShift.shift, add_sub_cancel_left, GreenShift.change]

theorem negative_example :
    radius (layer (-3) 2) = radius (layer 3 5) ∧
    delta (layer (-3) 2) (layer 3 5) = -6 := by
  rw [read_radius, read_radius, exact_delta]
  norm_num

theorem preserved (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (depth : ℕ → ℕ) :
    ((∑ i ∈ s a b, h a b i * radius (layer (X i) (depth i))) -
      |∑ i ∈ s a b, h a b i * restore (layer (X i) (depth i))|)/2 = area P a b := by
  simp only [read_radius, restore_eq, GreenWindowTensor.read_area P ha hab]
  rfl

theorem block_bound {ι : Type*} (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (g : Finset ι) (block : ι → Finset ℕ) (disj : (g : Set ι).PairwiseDisjoint block)
    (cover : g.biUnion block = s a b) :
    let D := GreenWindowTensor.net a b
    let B := ((∑ j ∈ g, GreenFoldBlocks.H (block j) (h a b) X) - |D|)/2
    area P a b ≤ B ∧ B ≤ (GreenFoldBlocks.H (s a b) (h a b) X - |D|)/2 := by
  rw [area_eq_full_window P ha hab, area_eq_cost ha hab]
  exact GreenFoldBlocks.cost_bounds _ _ _ (fun i _ => h_nonneg a b i) g block disj cover

#print axioms hamilton_tag
#print axioms shifted_square
#print axioms first
#print axioms read_radius
#print axioms read_signed
#print axioms restore_eq
#print axioms exact_delta
#print axioms missed
#print axioms shift_error
#print axioms negative_example
#print axioms preserved
#print axioms block_bound
end GreenSignedError
