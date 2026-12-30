import PrimeOrbResponse29

/-! # Mixed differences of columns on arbitrary quadruple grids -/
noncomputable section
namespace PrimeOrb.ResponseArea
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1400000
variable {w : ℕ}

def point (x y : Quad w) : ℤ := if x = y then 1 else 0

def alternating (a b c d x : Quad w) : ℤ :=
  (point a x - point b x) - (point c x - point d x)

def delta (a b c d : Quad w) (u : Quad w → ℤ) : ℤ :=
  (u a - u b) - (u c - u d)

theorem alternating_bound (a b c d x : Quad w) : |alternating a b c d x| ≤ 4 := by
  have unit (y : Quad w) : 0 ≤ point y x ∧ point y x ≤ 1 := by
    unfold point
    split <;> omega
  have ha := unit a
  have hb := unit b
  have hc := unit c
  have hd := unit d
  unfold alternating
  rw [abs_le]
  constructor <;> omega

theorem evaluate (a b c d : Quad w) (u : Quad w → ℤ) :
    pairing (alternating a b c d) u = delta a b c d u := by
  simp [pairing,alternating,sub_mul,sum_sub_distrib,point,ite_mul,delta]

def Visible (t : Fin (w+2) → Term w) (j : Fin (w+2)) (a b c d : Quad w) :=
  ∃ f g, masks 33 t j f ∧ masks 33 t j g ∧ pairing g target ≠ 0 ∧
    area (t j) f g ≠ 0 ∧ det (t j) f g ≠ 0 ∧
    |(delta a b c d (read (t j)) : ℝ)| ≤ |area (t j) f g|

theorem rectangle (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) (a b c d : Quad w) (zero : delta a b c d target = 0)
    (off : ∀ i, i ≠ j → delta a b c d (read (t i)) = 0)
    (ne : delta a b c d (read (t j)) ≠ 0) :
    Visible t j a b c d ∧ Separates 40 t := by
  obtain ⟨⟨g,hf,hg,hz,ha,hn,hle⟩,hs⟩ := transverse hw t ht j (alternating_bound a b c d)
    (fun i hi => (evaluate a b c d _).trans (off i hi)) ((evaluate a b c d _).trans zero)
    (by rwa [evaluate])
  rw [evaluate] at hle
  exact ⟨⟨_,g,hf,hg,hz,ha,hn,hle⟩,hs⟩

theorem collision (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) (a b : Quad w) (zero : target a = target b)
    (off : ∀ i, i ≠ j → read (t i) a = read (t i) b)
    (ne : read (t j) a ≠ read (t j) b) :
    Visible t j a b a a ∧ Separates 40 t := by
  apply rectangle hw t ht j a b a a
  · simp [delta,zero]
  · intro i hi
    simp [delta, off i hi]
  · simpa only [delta, sub_self, sub_zero] using sub_ne_zero.mpr ne

/-- In any height-40 failure, each target-balanced rectangle has
either no nonzero column differences or at least two. -/
theorem multiplicity (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 40 t) (a b c d : Quad w) (zero : delta a b c d target = 0)
    (j : Fin (w+2)) (ne : delta a b c d (read (t j)) ≠ 0) :
    ∃ i, i ≠ j ∧ delta a b c d (read (t i)) ≠ 0 := by
  by_contra! off
  exact bad (rectangle hw t ht j a b c d zero off ne).2

#print axioms rectangle
#print axioms collision
#print axioms multiplicity
end PrimeOrb.ResponseArea
end

