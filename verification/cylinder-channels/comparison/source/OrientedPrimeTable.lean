import CylinderDeterminant
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.Int.Basic

/-!
# Oriented integer matrix for a finite prime table

Split the product into A and B according to the sign of a turn.
The matrix has eigenvalues A and B on (1,−1) and (1,1) respectively.
Its determinant is exactly the full product. At a prime in the support,
exactly one of those directions is killed modulo p, and the same direction
is killed modulo the full prescribed power.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open Matrix Finset

def symmetric (A B : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(A+B)/2, (B-A)/2; (B-A)/2, (A+B)/2]

def axis (b : Bool) : Fin 2 → ℤ := ![1, if b then -1 else 1]

theorem halves {A B : ℤ} (ha : Odd A) (hb : Odd B) :
    (A + B) / 2 - (B - A) / 2 = A ∧ (A + B) / 2 + (B - A) / 2 = B := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  omega

theorem row_height {A B : ℤ} (ha : Odd A) (hb : Odd B) :
    symmetric A B 0 0 + |symmetric A B 0 1| = max A B := by
  obtain ⟨h, h'⟩ := halves ha hb
  change (A+B)/2 + |(B-A)/2| = max A B
  rw [abs_eq_max_neg]
  omega

theorem det_symmetric {A B : ℤ} (ha : Odd A) (hb : Odd B) :
    (symmetric A B).det = A * B := by
  rw [symmetric, Matrix.det_fin_two_of]
  obtain ⟨h, h'⟩ := halves ha hb
  calc
    _ = ((A+B)/2 - (B-A)/2) * ((A+B)/2 + (B-A)/2) := by ring
    _ = _ := by rw [h, h']

theorem symmetric_axis {A B : ℤ} (ha : Odd A) (hb : Odd B) (b : Bool) :
    (symmetric A B) *ᵥ axis b = (if b then A else B) • axis b := by
  obtain ⟨h, h'⟩ := halves ha hb
  funext i
  cases b <;> fin_cases i <;>
    simp [symmetric, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

variable (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ)

def side (b : Bool) : ℤ := ∏ p ∈ S.filter (fun p => tag p = b), (p.val : ℤ) ^ a p

def oriented := symmetric (side S tag a true) (side S tag a false)

theorem side_mul : side S tag a true * side S tag a false = (table S a).det := by
  rw [side, side, prod_filter, prod_filter, ← prod_mul_distrib, det_product]
  exact prod_congr rfl fun p _ => by cases tag p <;> simp

theorem side_dvd_iff (p : Nat.Primes) (b : Bool) :
    (p.val : ℤ) ∣ side S tag a b ↔ p ∈ S ∧ tag p = b ∧ 0 < a p := by
  have hp := Nat.prime_iff_prime_int.mp p.property
  rw [side, hp.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    have hd' : p.val ∣ q.val := Int.natCast_dvd_natCast.mp (hp.dvd_of_dvd_pow hd)
    have he : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd')
    subst q
    obtain ⟨hs, ht⟩ := mem_filter.mp hq
    refine ⟨hs, ht, Nat.pos_of_ne_zero ?_⟩
    intro hz
    rw [hz, pow_zero] at hd
    exact hp.not_dvd_one hd
  · rintro ⟨hs, ht, ha⟩
    exact ⟨p, mem_filter.mpr ⟨hs, ht⟩, dvd_pow_self _ ha.ne'⟩

variable (h2 : ∀ p ∈ S, 2 < p.val)

include h2

theorem side_odd (b : Bool) : Odd (side S tag a b) := by
  apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro p h
  exact ((p.property.odd_of_ne_two (h2 p (mem_filter.mp h).1).ne').natCast).pow

theorem det_oriented : (oriented S tag a).det = (table S a).det :=
  (det_symmetric (side_odd S tag a h2 true) (side_odd S tag a h2 false)).trans
    (side_mul S tag a)

theorem oriented_axis (b : Bool) :
    oriented S tag a *ᵥ axis b = side S tag a b • axis b := by
  rw [oriented, symmetric_axis (side_odd S tag a h2 true) (side_odd S tag a h2 false)]
  cases b <;> rfl

theorem axis_mod_iff (p : Nat.Primes) (b : Bool) :
    (∀ i, (p.val : ℤ) ∣ (oriented S tag a *ᵥ axis b) i) ↔
      p ∈ S ∧ tag p = b ∧ 0 < a p := by
  rw [oriented_axis S tag a h2, ← side_dvd_iff]
  constructor
  · intro h
    simpa [axis] using h 0
  · intro hd i
    exact dvd_mul_of_dvd_left hd _

theorem axis_mod_power {p : Nat.Primes} (hp : p ∈ S) (i : Fin 2) :
    (p.val : ℤ) ^ a p ∣ (oriented S tag a *ᵥ axis (tag p)) i := by
  rw [oriented_axis S tag a h2]
  have hd : (p.val : ℤ) ^ a p ∣ side S tag a (tag p) :=
    Finset.dvd_prod_of_mem (fun q : Nat.Primes => (q.val : ℤ) ^ a q) (mem_filter.mpr ⟨hp, rfl⟩)
  exact dvd_mul_of_dvd_left hd _

end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.halves
#print axioms FieldTarget.PrimePairs.CylinderDet.row_height
#print axioms FieldTarget.PrimePairs.CylinderDet.det_symmetric
#print axioms FieldTarget.PrimePairs.CylinderDet.symmetric_axis
#print axioms FieldTarget.PrimePairs.CylinderDet.side_mul
#print axioms FieldTarget.PrimePairs.CylinderDet.side_dvd_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.side_odd
#print axioms FieldTarget.PrimePairs.CylinderDet.det_oriented
#print axioms FieldTarget.PrimePairs.CylinderDet.oriented_axis
#print axioms FieldTarget.PrimePairs.CylinderDet.axis_mod_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.axis_mod_power
