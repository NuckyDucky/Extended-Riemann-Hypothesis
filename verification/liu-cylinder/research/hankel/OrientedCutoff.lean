import QuaternionPaint
import NilpotentCutoff

/-!
# Reading the mixed cutoff coefficient in the original quaternion frame

The two entries attached to an edge are **polynomial coefficients**.
The arithmetic weight on that edge is the existing archimedean-minus-prime
Hankel entry. No choice of a quaternion determines a prime or a return time.
-/
noncomputable section

namespace FieldTarget.CylinderThesis.Oriented

open Filter NumberField ArtinPrimitiveRootsConjecture Finset
open PrimeHorn.InnerPaint PrimeHorn.InnerPaint.Opening
open NewtonReview.SquareTest.PrimeExpansion

/-- The two parts of a partition use the old triplet marks (a,b,0)
with a the unmasked part and b the full integer coefficient. -/
def mark (masked : Bool) (z : ℤ) : Quaternion ℤ :=
  Triplet.paint (if masked then 0 else z) z 0

theorem mark_coordinates (b : Bool) (z : ℤ) :
    mark b z = ⟨0, if b then 0 else z, if b then z else 0, z⟩ := by
  cases b <;> simp [mark, Triplet.coordinates]

/-- Read the k coordinate in a frame oriented by the *left* endpoint. -/
def tilt (b : Bool) (p r : Quaternion ℤ) : ℝ :=
  if b then -((p * r).imK : ℝ) else ((p * r).imK : ℝ)

/-- The scalar part of a product of two pure quaternions is minus the dot product. -/
def dotRead (p r : Quaternion ℤ) : ℝ := -((p * r).re : ℝ)

theorem crossing (b c : Bool) (z w : ℤ) :
    tilt b (mark b z) (mark c w) = if b = c then 0 else (z : ℝ) * w := by
  cases b <;> cases c <;> simp [tilt, mark_coordinates]

/-- An independent edge reading by the old reciprocal-cycle color map,
restricted to two real inputs. This does not assert periodicity. -/
theorem axis_edge (b c : Bool) (z w : ℤ) :
    dotRead (mark b z) (mark c w) + tilt b (mark b z) (mark c w) =
      -(Dottie.Paint.axis (Dottie.Paint.color (z : ℂ) (w : ℂ))).imK := by
  rw [Dottie.Paint.axis_coords, crossing]
  cases b <;> cases c <;>
    simp [dotRead, mark_coordinates, Complex.mul_re] <;> ring

theorem edge_total (b c : Bool) (z w : ℤ) :
    dotRead (mark b z) (mark c w) + tilt b (mark b z) (mark c w) =
      2 * ((z : ℝ) * w) := by
  rw [axis_edge, Dottie.Paint.axis_coords]
  simp [Complex.mul_re]

variable (K : Type) [Field K] [NumberField K]

/-- The same signed edge is present in both directions in the Hankel square. -/
def raw {n : ℕ} (m : ℕ → Bool) (q : Row n) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), entry K n (i+j) *
    ((mark (m i) (coefficients q i) * mark (m j) (coefficients q j)).imK : ℝ)

theorem raw_zero {n : ℕ} (m : ℕ → Bool) (q : Row n) : raw K m q = 0 := by
  have h : raw K m q = -raw K m q := by
    unfold raw
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm j i]
    cases hi : m i <;> cases hj : m j <;> simp [mark_coordinates, mul_comm]
  linarith only [h]

def total {n : ℕ} (m : ℕ → Bool) (q : Row n)
    (f : Bool → Quaternion ℤ → Quaternion ℤ → ℝ) : ℝ :=
  ∑ e ∈ (primeForm K n).edges, (primeForm K n).coeff e *
    f (m e.1) (mark (m e.1) (coefficients q e.1)) (mark (m e.2) (coefficients q e.2))

def signedK {n : ℕ} (m : ℕ → Bool) (q : Row n) := total K m q tilt

def negScalar {n : ℕ} (m : ℕ → Bool) (q : Row n) := total K m q (fun _ ↦ dotRead)

/-- Changing the frame before summing restores the square-zero coefficient,
including its sign, for every integer box row and every partition. -/
theorem signedK_eq {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    signedK K m q = (painted K m q).snd := by
  rw [painted, (components _ _ _).2]
  unfold signedK total form
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [crossing]
  cases hi : m e.1 <;> cases hj : m e.2 <;>
    simp [primeForm, along, across, vector, liftInt, hi, hj]

theorem twice_gap {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    negScalar K m q + signedK K m q = 2 * Gap K (coefficients q) n := by
  rw [← finite_gap]
  unfold negScalar signedK total form
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← mul_add, edge_total]
  simp only [primeForm, liftInt]
  ring

theorem recover {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    negScalar K m q = 2 * diagonal K m q + signedK K m q ∧
    negScalar K m q - 3 * signedK K m q = 2 * Gap K (coefficients (reflect m q)) n := by
  have h := twice_gap K m q
  rw [(gaps K m q).1, ← signedK_eq] at h
  rw [(gaps K m q).2, ← signedK_eq]
  constructor <;> linarith only [h]

/-- This mask may be chosen *after* seeing the row. -/
def Test (n : ℕ) (pick : Row n → ℕ → Bool) : Prop :=
  ∀ q : Row n, 2 * |signedK K (pick q) q| ≤
    2 + negScalar K (pick q) q - signedK K (pick q) q

theorem pass_iff_test (n : ℕ) (pick : Row n → ℕ → Bool) :
    Pass K n ↔ Test K n pick := by
  constructor
  · intro h q
    rw [(recover K (pick q) q).1, signedK_eq]
    linarith only [(pass_iff_paint K (pick q) n).mp h q]
  · intro h q
    have hq := h q
    rw [(recover K (pick q) q).1, signedK_eq] at hq
    rw [(gaps K (pick q) q).1]
    linarith only [hq, neg_le_abs (painted K (pick q) q).snd]

theorem field_iff_test (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ ∃ᶠ n : ℕ in atTop, Test K n (pick n) := by
  simp_rw [← pass_iff_test]
  exact field_iff_pass K

theorem test_iff_region (pick : ∀ n, Row n → ℕ → Bool) :
    (∃ᶠ n : ℕ in atTop, Test K n (pick n)) ↔ Region K :=
  (field_iff_test K pick).symm.trans (field_iff_region K)

end FieldTarget.CylinderThesis.Oriented
end
#print axioms FieldTarget.CylinderThesis.Oriented.raw_zero
#print axioms FieldTarget.CylinderThesis.Oriented.signedK_eq
#print axioms FieldTarget.CylinderThesis.Oriented.recover
#print axioms FieldTarget.CylinderThesis.Oriented.pass_iff_test
#print axioms FieldTarget.CylinderThesis.Oriented.test_iff_region
