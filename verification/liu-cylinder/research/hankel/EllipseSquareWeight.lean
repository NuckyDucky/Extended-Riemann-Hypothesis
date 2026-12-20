import EllipseCorrection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
A signed distinction between the square of a prime in the principal
ellipse and the square of its class in the six-element group.
This section is finite. It takes no average over a population of primes.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Square
open S3Windows

def hit (g : G) : ℤ := if g = e then 1 else 0

def weight (δ : ℝ) (n : ℤ) : ℝ := 1 - δ * reps A n / 4
def classWeight (δ : ℝ) (g : G) : ℝ := 1 - δ * hit g

theorem corrected_count {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    corrected A p k = 4 * hit (power (byCylinder p) (k+1)) := by
  have ha := corrected_identity hp h k
  have he : ∀ g : G, hits g e = 6 * hit g := by
    simp only [G, Prod.forall]
    decide
  rw [he] at ha
  omega

theorem primary {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    reps A p = 4 * hit (byCylinder p) := by
  have h1 : ∀ a : G, power a 1 = a := by
    simp only [G, Prod.forall]
    decide
  simpa only [corrected, zero_add, h1] using corrected_count hp h 0

theorem signed_shift {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    reps A ((p:ℤ)^(k+2)) - 4 * hit (power (byCylinder p) (k+2)) =
      parity (byCylinder p) * reps A ((p:ℤ)^k) := by
  have hr : Rule p (byCylinder p) := by
    rw [every_level hp.pos]
    exact first_rule (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos) (prime_not23 hp h)
  have hs := corrected_count hp h (k+1)
  rw [corrected,sign_at (Nat.prime_iff_prime_int.mp hp) hr] at hs
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hs).trans (add_comm _ _))

theorem at_one : reps A 1 = 2 := by
  obtain ⟨hx,hy⟩ := one_read
  unfold diff at hx
  unfold mass at hy
  omega

theorem square_parity {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    reps A ((p:ℤ)^2) - 4 * hit (power (byCylinder p) 2) = 2 * parity (byCylinder p) := by
  have hr := signed_shift hp h 0
  rw [zero_add,pow_zero,at_one,mul_comm (parity (byCylinder p))] at hr
  exact hr

theorem square_count {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    reps A ((p:ℤ)^2) = reps A p + 2 := by
  have he : ∀ g : G, 4 * hit (power g 2) + 2 * parity g = 4 * hit g + 2 := by
    simp only [G, Prod.forall]
    decide
  rw [primary hp h, ← he]
  exact (sub_eq_iff_eq_add.mp (square_parity hp h)).trans (add_comm _ _)

theorem square_23 : reps A ((23:ℤ)^2) = 2 ∧ reps A 23 = 2 := by
  exact ⟨(exceptional_power 2).1, by simpa using (exceptional_power 1).1⟩

theorem signed_square (δ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    weight δ ((p:ℤ)^2) = classWeight δ (power (byCylinder p) 2) -
      δ * parity (byCylinder p) / 2 := by
  have hr := congrArg (fun x : ℤ => (x : ℝ)) (sub_eq_iff_eq_add.mp (square_parity hp h))
  push_cast at hr
  unfold weight classWeight
  rw [hr]
  ring

theorem half_log (δ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    (1/2) * weight δ ((p:ℤ)^2) * Real.log ((p:ℝ)^2) =
      (weight δ p - δ/2) * Real.log p := by
  unfold weight
  rw [square_count hp h,Real.log_pow]
  push_cast
  ring

theorem average (δ : ℝ) :
    (S3Windows.all.map (fun g => classWeight δ (power g 2) - δ * parity g / 2)).sum =
      6 * (1 - 2*δ/3) := by
  have he : (S3Windows.all.map (fun g => hit (power g 2))) = [1,0,0,1,1,1] := by decide
  have hp : (S3Windows.all.map parity) = [1,1,1,-1,-1,-1] := by decide
  have hw : ∀ l : List G, (l.map (fun g => classWeight δ (power g 2) - δ * parity g / 2)).sum =
      (l.length : ℝ) - δ * ((l.map (fun g => hit (power g 2))).sum : ℤ) -
        δ * ((l.map parity).sum : ℤ) / 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [ih]
      simp only [classWeight]
      push_cast
      ring
  rw [hw,he,hp,show S3Windows.all.length = 6 from rfl]
  norm_num
  ring

#print axioms signed_shift
#print axioms primary
#print axioms square_parity
#print axioms square_count
#print axioms square_23
#print axioms signed_square
#print axioms half_log
#print axioms average
end FieldTarget.CylinderThesis.Ellipse.Square
