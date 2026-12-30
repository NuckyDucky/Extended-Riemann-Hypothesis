import QuaternionOrder
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Full ordered products for the degree-four scan

Use the Hamilton conventions of PaintBlock and QuaternionOrder. The
chronological variable is central. The factors are multiplied left to
right. Each sample closes its rectangle before the next sample starts.
-/
noncomputable section
namespace PrimeOrb.QuaternionScan
open FieldTarget.Spire FieldTarget.Spire.Block
open FieldTarget.CylinderThesis.Triad (s s_pos)
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600

abbrev P := Polynomial H

/-- Actual coefficients of a product in the given order. -/
theorem coeff_product (p q : P) (n : ℕ) :
    (p*q).coeff n = chronological p.coeff q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Read the first three coefficients by the existing double-mark jet.
The mixed entry stores twice the quadratic coefficient. -/
def low (p : P) : Second.R := Second.jet (p.coeff 0) (p.coeff 1) (p.coeff 2)

theorem low_mul (p q : P) : low (p*q) = low p * low q := by
  unfold low
  rw [Second.jet_mul, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,
    coeff_product p q 2]
  norm_num [chronological, sum_range_succ]

theorem low_one : low 1 = 1 := by
  simp only [low, Polynomial.coeff_one]
  norm_num [Second.jet_one]

def edge (z : H) : P := 1 + Polynomial.C z * Polynomial.X

theorem low_edge (z : H) : low (edge z) = Second.stroke z := by
  rw [Second.stroke_eq]
  simp only [low, edge, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  norm_num

def square (x y : ℝ) : P :=
  edge (base x) * edge (side y) * edge (-base x) * edge (-side y)

theorem low_square (x y : ℝ) : low (square x y) = tile x y := by
  simp only [square, low_mul, low_edge, tile]

variable {I : Type}

def orderedProduct (x y : I → ℝ) (is : List I) : P :=
  (is.map fun i => square (x i) (y i)).prod

theorem low_ordered (x y : I → ℝ) (is : List I) :
    low (orderedProduct x y is) = integrate x y is := by
  induction is with
  | nil => exact low_one
  | cons i is ih =>
    change low (square (x i) (y i) * orderedProduct x y is) =
      tile (x i) (y i) * integrate x y is
    rw [low_mul,low_square,ih]

def Closed (p : P) (E L F : ℝ) : Prop :=
  p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = ink E L F

theorem closed_ordered (x y : I → ℝ) (is : List I) :
    Closed (orderedProduct x y is)
      (is.map (fun i => x i ^ 2 + y i ^ 2)).sum
      (is.map (fun i => x i * |y i|)).sum
      (is.map (fun i => x i * y i)).sum := by
  exact Second.jet_inj.mp ((low_ordered x y is).trans (ordered x y is))

theorem closed_finite (x y : I → ℝ) (S : Finset I) :
    Closed (orderedProduct x y S.toList)
      (∑ i ∈ S, (x i ^ 2 + y i ^ 2)) (∑ i ∈ S, x i * |y i|) (∑ i ∈ S, x i * y i) := by
  exact Second.jet_inj.mp ((low_ordered x y S.toList).trans (Block.fin x y S))

def calibration : P := square 1 1 * square 1 (-1)

theorem closed_calibration : Closed calibration 4 2 0 := by
  apply Second.jet_inj.mp
  change low calibration = _
  rw [calibration,low_mul,low_square,low_square,tile_eq,tile_eq,merge]
  norm_num

def Through (p q : P) (k : ℕ) : Prop := ∀ n ≤ k, (p*q).coeff n = (q*p).coeff n

def diff (p q : P) : H := (p*q).coeff 4 - (q*p).coeff 4

variable {p q : P} {E L F U M G : ℝ}

theorem through_three (hp : Closed p E L F) (hq : Closed q U M G) :
    Through p q 3 := by
  intro n hn
  rw [coeff_product,coeff_product]
  exact early _ _ hp.1 hq.1 hp.2.1 hq.2.1 n (by omega)

theorem difference (hp : Closed p E L F) (hq : Closed q U M G) :
    diff p q = base (2*s*(F*M-L*G)) := by
  rw [diff,coeff_product,coeff_product]
  exact fourth _ _ hp.1 hq.1 hp.2.1 hq.2.1 E L F U M G hp.2.2 hq.2.2

theorem through_four (h : Through p q 3) :
    Through p q 4 ↔ (p*q).coeff 4 = (q*p).coeff 4 := by
  refine ⟨fun e => e 4 le_rfl,fun e n hn => ?_⟩
  by_cases h4 : n = 4
  · exact h4.symm ▸ e
  · exact h n (by omega)

theorem detects {z : ℝ} (h : diff p q = base (4*s*z)) :
    (p*q).coeff 4 = (q*p).coeff 4 ↔ z = 0 := by
  rw [← sub_eq_zero, ← diff, h]
  constructor
  · intro eq
    have e := congrArg (fun x : H => x.imI) eq
    change 4*s*z = 0 at e
    exact (mul_eq_zero.mp e).resolve_left (mul_pos (by norm_num) s_pos).ne'
  · intro eq
    rw [eq,mul_zero]
    apply Quaternion.ext <;> simp [base]

variable [Fintype I]

def scan (f g : I → ℤ) : P :=
  orderedProduct (fun i => (g i : ℝ)) (fun i => (f i : ℝ)) (univ : Finset I).toList

def pairing (f g : I → ℤ) : ℤ := ∑ i, f i * g i

theorem closed_scan (f g : I → ℤ) :
    Closed (scan f g)
      (∑ i, ((g i : ℝ)^2 + (f i : ℝ)^2))
      (∑ i, (g i : ℝ)*|(f i : ℝ)|) (pairing f g : ℝ) := by
  have h : (pairing f g : ℝ) = ∑ i, (g i : ℝ) * (f i : ℝ) := by
    simp only [pairing,Int.cast_sum,Int.cast_mul,mul_comm]
  rw [h]
  exact closed_finite _ _ _

theorem scan_early (f g : I → ℤ) : Through (scan f g) calibration 3 :=
  through_three (closed_scan f g) closed_calibration

theorem scan_diff (f g : I → ℤ) :
    diff (scan f g) calibration = base (4*s*(pairing f g : ℝ)) := by
  rw [difference (closed_scan f g) closed_calibration]
  congr 1
  ring

theorem scan_four (f g : I → ℤ) :
    (scan f g * calibration).coeff 4 = (calibration * scan f g).coeff 4 ↔
      pairing f g = 0 := by
  rw [detects (scan_diff f g)]
  exact_mod_cast Iff.rfl

theorem scan_iff (f g : I → ℤ) :
    Through (scan f g) calibration 4 ↔ pairing f g = 0 :=
  (through_four (scan_early f g)).trans (scan_four f g)

/-- A calibration with abscissas depending linearly on g.
Two passes use ordinates +1 and -1 on the same abscissas. -/
def balanced (h g : I → ℤ) : P :=
  let x := fun i => (h i : ℝ) * (g i : ℝ)
  let l := (univ : Finset I).toList
  orderedProduct x (fun _ => 1) l * orderedProduct x (fun _ => -1) l

theorem closed_balanced (h g : I → ℤ) :
    ∃ E, Closed (balanced h g) E (2*(pairing h g : ℝ)) 0 := by
  let x := fun i => (h i : ℝ) * (g i : ℝ)
  refine ⟨(∑ i, (x i ^ 2 + 1^2)) + (∑ i, (x i ^ 2 + (-1)^2)), ?_⟩
  apply Second.jet_inj.mp
  change low (balanced h g) = _
  unfold balanced
  dsimp only
  rw [low_mul,low_ordered,low_ordered,Block.fin,Block.fin,merge]
  simp [x,pairing,two_mul]

theorem both_early (f h g : I → ℤ) : Through (scan f g) (balanced h g) 3 := by
  obtain ⟨_,hb⟩ := closed_balanced h g
  exact through_three (closed_scan f g) hb

theorem both_diff (f h g : I → ℤ) :
    diff (scan f g) (balanced h g) =
      base (4*s*((pairing f g : ℝ)*(pairing h g : ℝ))) := by
  obtain ⟨_,hb⟩ := closed_balanced h g
  rw [difference (closed_scan f g) hb]
  congr 1
  ring

theorem both_iff (f h g : I → ℤ) :
    Through (scan f g) (balanced h g) 4 ↔ pairing f g = 0 ∨ pairing h g = 0 := by
  rw [through_four (both_early f h g), detects (both_diff f h g), mul_eq_zero]
  simp

theorem diagonal_iff (f g : I → ℤ) :
    Through (scan f g) (balanced f g) 4 ↔ pairing f g = 0 := by
  rw [both_iff, or_self]

end PrimeOrb.QuaternionScan
end

#print axioms PrimeOrb.QuaternionScan.low_ordered
#print axioms PrimeOrb.QuaternionScan.closed_calibration
#print axioms PrimeOrb.QuaternionScan.scan_early
#print axioms PrimeOrb.QuaternionScan.scan_diff
#print axioms PrimeOrb.QuaternionScan.scan_iff
#print axioms PrimeOrb.QuaternionScan.both_diff
#print axioms PrimeOrb.QuaternionScan.diagonal_iff
