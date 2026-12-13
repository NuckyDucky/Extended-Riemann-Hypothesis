import DedekindDiscriminant23CompletedProduct
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CylinderCubicCorrection

section Local
variable {K : Type*} [Field K]

/-- The two choices of the square root of 69 give the two Cardano radicands. -/
theorem resolvent_pair (r : K) (hr : r^2 = 69) (h₁₈ : (18 : K) ≠ 0) :
    (9+r)/18 + (9-r)/18 = 1 ∧
    27 * ((9+r)/18) * ((9-r)/18) = 1 := by
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination -27 * hr

/-- If u and v are paired cube roots, their sum is a root of X³-X-1. -/
theorem cardano_root (u v : K) (hpair : 3*(u*v) = 1) (hsum : u^3+v^3 = 1) :
    (u+v)^3 - (u+v) - 1 = 0 := by
  linear_combination hsum + (u+v)*hpair

theorem frobenius_step (p m : ℕ) [ExpChar K p] (hp : p = 3*m+1)
    (u v : K) (hpair : 3*(u*v) = 1) :
    (u+v)^p = (u^3)^m*u + ((u^3)^m)⁻¹*v := by
  let F := frobenius K p
  have hu : u ≠ 0 := by rintro rfl; simp at hpair
  have h₃ : (3 : K) ≠ 0 := by intro h; simp [h] at hpair
  have huv : u*v = (3 : K)⁻¹ := by
    apply mul_left_cancel₀ h₃
    simpa [h₃] using hpair
  have hfix : F (u*v) = u*v := by rw [huv, map_inv₀, map_ofNat]
  have hfu : F u = (u^3)^m*u := by
    change u^p = _
    rw [hp, pow_succ, pow_mul]
  have hfv : (u^3)^m * F v = v := by
    apply mul_left_cancel₀ hu
    calc u*((u^3)^m * F v) = F u * F v := by rw [hfu]; ring
         _ = u*v := (F.map_mul u v).symm.trans hfix
  have hv : F v = ((u^3)^m)⁻¹*v := by
    conv_rhs => rw [← hfv]
    simp [hu]
  change F (u+v) = _
  rw [map_add, hfu, hv]

theorem rotation_fixes_root_iff (c u v : K) (hc : c^3 = 1) (hsep : u^3 ≠ v^3) :
    c*u+c⁻¹*v = u+v ↔ c = 1 := by
  have hc₀ : c ≠ 0 := by rintro rfl; simp at hc
  constructor
  · intro h
    have hf : (c-1)*(c*u-v) = 0 := by
      calc (c-1)*(c*u-v) = c*(c*u+c⁻¹*v)-c*(u+v) := by field_simp; ring
           _ = 0 := by rw [h, sub_self]
    rcases mul_eq_zero.mp hf with hh|hh
    · exact sub_eq_zero.mp hh
    · have hv := sub_eq_zero.mp hh
      exact False.elim (hsep (by rw [← hv, mul_pow, hc, one_mul]))
  · rintro rfl
    simp

/-- If u³ lies in the prime field, Frobenius fixes this root exactly when
its cubic residue is 1. Distinct Cardano radicands exclude the double root. -/
theorem root_fixed_iff_residue_one (p m : ℕ) [ExpChar K p] (hp : p = 3*m+1)
    (u v : K) (hpair : 3*(u*v) = 1) (hsep : u^3 ≠ v^3) (hw : (u^3)^p = u^3) :
    (u+v)^p = u+v ↔ (u^3)^m = 1 := by
  have hu : u ≠ 0 := by rintro rfl; simp at hpair
  have hc : ((u^3)^m)^3 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hu)
    rw [← pow_mul, Nat.mul_comm m 3, ← pow_succ, ← hp, one_mul, hw]
  rw [frobenius_step p m hp u v hpair]
  exact rotation_fixes_root_iff _ _ _ hc hsep

end Local

/-- In the integral cube-root paint order the square of the displacement
from 1 is a multiple of 3. This gives the dual generator after reduction. -/
theorem displaced_paint_square {R : Type*} [CommRing R] (q : R) (hq : q^2+q+1 = 0) :
    (q-1)^2 = -3*q := by linear_combination hq

/-- The two turn eigenvalues of a three-cycle give the local Euler denominator. -/
theorem turn_euler_denominator {R : Type*} [CommRing R] (q z : R) (hq : q^2+q+1 = 0) :
    (1-q*z)*(1-q^2*z) = 1+z+z^2 := by
  linear_combination ((q-1)*z^2-z)*hq

abbrev PaintModThree := DualNumber (ZMod 3)
private instance : DecidableEq PaintModThree :=
  inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))

theorem dual_paint_cycle :
    let e : PaintModThree := DualNumber.eps
    e ≠ 0 ∧ e^2 = 0 ∧ (1+e)^2 = 1-e ∧ (1+e)^3 = 1 ∧
    (1+e).snd = 1 ∧ (1-e).snd = -1 ∧ (1+e) ≠ (1-e) := by decide +kernel

/-- The three marked units 1+tε. Rotations translate t and reflection negates it. -/
def moveMark (reflected : Bool) (offset t : ZMod 3) : PaintModThree :=
  ⟨1, offset + (if reflected then -t else t)⟩

/-- Observing the marks at t=0,1 distinguishes all six affine permutations. -/
theorem six_distinct_moves : ∀ (b c : Bool) (i j : ZMod 3),
    (moveMark b i 0 = moveMark c j 0 ∧ moveMark b i 1 = moveMark c j 1) ↔
      b = c ∧ i = j := by decide +kernel

/-- Decode the signed integer paint from the action on the three labels. -/
theorem dual_move_weight : ∀ (b : Bool) (i : ZMod 3),
    1 - ((Finset.univ.filter (fun t : ZMod 3 => (moveMark b i t).snd = t)).card : ℤ) =
      (if b then 0 else if i = 0 then -2 else 1) := by decide +kernel

open FieldTarget DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.AbelianQuotient.Theta DedekindZetaZeroFree.Hecke

/-- The actual pole-cleared sextic and quadratic at the same super-zeta
input w=2s. The square of the nontrivial class factor is retained. -/
theorem sextic_quadratic_at_double (s : ℂ) :
    let w := 2*s
    let W := mixedThetaPair Discriminant23GaloisField
    let F := mixedThetaPair (discriminant23QuadraticSubfield : Type)
    w*(1-w)*W.Λ₀ w - W.f₀ =
      (w*(1-w)*F.Λ₀ w - F.f₀) * discriminant23CharacterFold w ^ 2 := by
  dsimp only
  rw [discriminant23_continued_completed_base]
  exact discriminant23_continued_completed_class_product _

end CylinderCubicCorrection

#print axioms CylinderCubicCorrection.resolvent_pair
#print axioms CylinderCubicCorrection.cardano_root
#print axioms CylinderCubicCorrection.frobenius_step
#print axioms CylinderCubicCorrection.rotation_fixes_root_iff
#print axioms CylinderCubicCorrection.root_fixed_iff_residue_one
#print axioms CylinderCubicCorrection.sextic_quadratic_at_double
#print axioms CylinderCubicCorrection.displaced_paint_square
#print axioms CylinderCubicCorrection.turn_euler_denominator
#print axioms CylinderCubicCorrection.dual_paint_cycle
#print axioms CylinderCubicCorrection.six_distinct_moves
#print axioms CylinderCubicCorrection.dual_move_weight
