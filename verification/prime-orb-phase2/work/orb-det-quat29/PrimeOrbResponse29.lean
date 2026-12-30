import PrimeOrbTriangleCore29
import PrimeOrbQuaternion29

/-!
# Quaternion area of two column responses

The first coordinate is the omitted column, the second is the target.
Their increments run in the j,k quaternion plane in chronological order.
The two straight strokes and the return chord bound a triangle. The real
polygon reading is half the integer minor. The imaginary i-coordinate of
the ordered integral is the minor itself. The mixed jet reads twice that.
-/
noncomputable section
namespace PrimeOrb.ResponseArea
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {w r : ℕ}

def response (z : Term w) (f : Quad w → ℤ) : Map.Plane :=
  (pairing f (read z), pairing f target)

def walk (z : Term w) (f g : Quad w → ℤ) := [response z f, response z g]

def det (z : Term w) (f g : Quad w → ℤ) : ℤ :=
  pairing f (read z) * pairing g target - pairing g (read z) * pairing f target

def area (z : Term w) (f g : Quad w → ℤ) : ℝ :=
  (QuaternionArea.integral (walk z f g)).imI

theorem integer (z : Term w) (f g : Quad w → ℤ) : area z f g = (det z f g : ℝ) := by
  rw [area, QuaternionArea.signed]
  simp [walk,response,det,Map.area,Map.wedge]
  ring

theorem normalization (o : SignedArea.Point) (z : Term w) (f g : Quad w → ℤ) :
    2 * SignedArea.reading o (walk z f g) = area z f g ∧
    (QuaternionArea.ordered (walk z f g)).snd.snd.imI = 2 * area z f g ∧
    area z f g = (det z f g : ℝ) ∧ area z g f = -area z f g := by
  refine ⟨(QuaternionArea.chord o _).symm, ?_, integer _ _ _, ?_⟩
  · rw [(QuaternionArea.mixed o _).2.2, area, QuaternionArea.signed]
  · rw [integer, integer]
    unfold det
    push_cast
    ring

theorem polarized (z : Term w) (f g : Quad w → ℤ) :
    area z f g ≠ 0 ↔ det z f g ≠ 0 := by
  rw [integer]
  simp

/-- A short first response, paired with a height-33 one, is enough for
a height-40 separator. No condition on the support of either mark. -/
theorem separate (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin r) {f g : Quad w → ℤ} (h : ∀ x, |f x| ≤ 4)
    (off : ∀ i, i ≠ j → pairing f (read (t i)) = 0)
    (hg : masks 33 t j g) (ha : area (t j) f g ≠ 0) : Separates 40 t := by
  let A := pairing f (read (t j))
  let B := pairing g (read (t j))
  let m := fun x => A*g x - B*f x
  have hA : |A| ≤ 4 * 2^(6*w) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Quad w, (4:ℤ) * 2^(2*w) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul (h x) (CylinderTest.read_bound _ (ht j) x) (abs_nonneg _) (by decide)
      _ = _ := by
        rw [sum_const, card_univ, card_quad, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          show 6*w = 4*w+2*w by omega, pow_add]
        ring
  have hB : |B| ≤ 2^(39*w) := Triangle.cost _ (ht j) hg.1
  have eq (u : Quad w → ℤ) : pairing m u = A * pairing g u - B * pairing f u := by
    simp only [pairing,m,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  refine ⟨m,fun x => ?_,fun i => ?_,?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hA (hg.1 x) (abs_nonneg _) (by positivity))
      (mul_le_mul hB (h x) (abs_nonneg _) (by positivity))).trans ?_
    calc
      _ = (2:ℤ)^(3+39*w) := by
        rw [mul_assoc, ← pow_add, show 6*w+33*w = 39*w by omega, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  · change pairing m _ = 0
    rw [eq]
    by_cases hi : i = j
    · subst i
      exact sub_eq_zero.mpr (mul_comm A B)
    · rw [hg.2 i hi,off i hi,mul_zero,mul_zero,sub_zero]
  · change pairing m target ≠ 0
    rw [eq]
    exact (polarized _ _ _).mp ha

/-- Quantitative condition for a fixed first mask. The second is
constructed by the shorter-list theorem, with no separation assumption. -/
theorem transverse (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) {f : Quad w → ℤ} (h : ∀ x, |f x| ≤ 4)
    (off : ∀ i, i ≠ j → pairing f (read (t i)) = 0) (zero : pairing f target = 0)
    (ne : pairing f (read (t j)) ≠ 0) :
    (∃ g, masks 33 t j f ∧ masks 33 t j g ∧ pairing g target ≠ 0 ∧
      area (t j) f g ≠ 0 ∧ det (t j) f g ≠ 0 ∧
      |(pairing f (read (t j)) : ℝ)| ≤ |area (t j) f g|) ∧ Separates 40 t := by
  obtain ⟨g,hg,kill,hit⟩ := Triangle.one_more hw (fun i => t (j.succAbove i))
    (fun i => ht _)
  have gm : masks 33 t j g := by
    refine ⟨hg,fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    exact kill k
  have gn : pairing g target ≠ 0 := hit
  have d : det (t j) f g = pairing f (read (t j)) * pairing g target := by
    rw [det,zero,mul_zero,sub_zero]
  have dn : det (t j) f g ≠ 0 := d.symm ▸ mul_ne_zero ne gn
  have an := (polarized _ _ _).mpr dn
  refine ⟨⟨g,⟨fun x => (h x).trans ?_,off⟩,gm,gn,an,dn,?_⟩, separate hw t ht j h off gm an⟩
  · exact (show (4:ℤ) ≤ 2^2 by decide).trans (pow_le_pow_right₀ (by decide) (by omega))
  · rw [integer,d,Int.cast_mul,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast Int.one_le_abs gn)

/-- Failure forces every column to respect all height-four relations
among the target and the remaining columns. -/
theorem preserve (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 40 t) (j : Fin (w+2)) {f : Quad w → ℤ} (h : ∀ x, |f x| ≤ 4)
    (off : ∀ i, i ≠ j → pairing f (read (t i)) = 0) (zero : pairing f target = 0) :
    pairing f (read (t j)) = 0 :=
  Classical.byContradiction fun ne => bad (transverse hw t ht j h off zero ne).2

#print axioms normalization
#print axioms separate
#print axioms transverse
#print axioms preserve
end PrimeOrb.ResponseArea
end

