import WeightedWordPolynomials
import QuaternionPlaceLifts
import Mathlib.RingTheory.Coprime.Lemmas
import Batteries.Tactic.OpenPrivate

/-! One affine reading selects a place over 73 and a place over 89.
Reducing powers modulo the same quadratic relation keeps two turns at
every depth. The squared norm still pays for both prime powers. -/

namespace FieldTarget.QuaternionPlaceMatrices

open SuperZeta.Reciprocal
open private isUnit_of_reduction_ne_zero from QuaternionPlaceLifts
open scoped BigOperators

/-- The coefficients of `((6-d)*(8-d))^r` after reduction by
`d^2 - 6*d + 73 = 0`. -/
def placeProductWeights : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | r + 1 =>
    let (a, b) := placeProductWeights r
    (-25 * a + 584 * b, -8 * a - 73 * b)

def placeProductCoefficients (r : ℕ) : List ℤ :=
  [(placeProductWeights r).1, (placeProductWeights r).2]

theorem placeProductWord_length (r : ℕ) (left : Bool) :
    (coefficientWord left (placeProductCoefficients r)).length = 2 := by
  rw [coefficientWord_length]
  rfl

theorem placeProductCoefficients_eval {R : Type*} [CommRing R] {d : R}
    (hd : d ^ 2 = 6 * d - 73) (r : ℕ) :
    coefficientValue d (placeProductCoefficients r) = ((6 - d) * (8 - d)) ^ r := by
  have hFactor : (6 - d) * (8 - d) = -25 - 8 * d := by linear_combination hd
  have hAffine (a b : ℤ) : coefficientValue d [a, b] = (a : R) + (b : R) * d := by
    simp [coefficientValue, mul_comm]
  simp only [placeProductCoefficients, hAffine]
  induction r with
  | zero => simp [placeProductWeights]
  | succ r ih =>
    rw [pow_succ, ← ih, hFactor]
    simp only [placeProductWeights, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat]
    linear_combination (8 * ((placeProductWeights r).2 : R)) * hd

/-- The squared absolute value at `d = 3 + 8j`. -/
def affineSquaredNorm (a b : ℤ) : ℤ := (a + 3 * b) ^ 2 + (8 * b) ^ 2

theorem placeProductWeights_norm (r : ℕ) :
    affineSquaredNorm (placeProductWeights r).1 (placeProductWeights r).2 = (73 * 89 : ℤ) ^ r := by
  induction r with
  | zero => norm_num [affineSquaredNorm, placeProductWeights]
  | succ r ih =>
    rw [pow_succ, ← ih]
    simp only [affineSquaredNorm, placeProductWeights]
    ring

private theorem diagonal_quadratic {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = -1) :
    (3 + 8 * s) ^ 2 = 6 * (3 + 8 * s) - 73 := by
  linear_combination 64 * hs

private theorem intCast_pow_succ_zero {p n : ℕ} {a : ℤ} (ha : (a : ZMod p) = 0) :
    (a : ZMod (p ^ (n + 1))) ^ (n + 1) = 0 := by
  have h := pow_dvd_pow_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha) (n + 1)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ (n + 1)) (p ^ (n + 1))).mpr
    (by simpa only [Nat.cast_pow] using h)
  simpa only [Int.cast_pow] using hcast

private theorem placeProduct_at_level {p n : ℕ} (hp : p.Prime) {s : ℤ}
    (hRoot : (s : ZMod (p ^ (n + 1))) ^ 2 = -1)
    (hMarked : (3 + 8 * (s : ZMod p) = 6) ∨ (3 + 8 * (s : ZMod p) = 8))
    (hOther : (6 - (3 - 8 * (s : ZMod p))) * (8 - (3 - 8 * (s : ZMod p))) ≠ 0) :
    let matrix := placeMatrix (s : ZMod (p ^ (n + 1))) (quadraticPlane 3 8)
    coefficientValue (matrix 0 0) (placeProductCoefficients (n + 1)) = 0 ∧
      IsUnit (coefficientValue (matrix 1 1) (placeProductCoefficients (n + 1))) := by
  let R := ZMod (p ^ (n + 1))
  let _ : Fact p.Prime := ⟨hp⟩
  have hNeg : (-(s : R)) ^ 2 = -1 := by simpa only [neg_sq] using hRoot
  have h₀ : (placeMatrix (s : R) (quadraticPlane 3 8)) 0 0 = 3 + 8 * (s : R) := by
    simp [placeMatrix, quadraticPlane, mul_comm]
  have h₁ : (placeMatrix (s : R) (quadraticPlane 3 8)) 1 1 = 3 + 8 * -(s : R) := by
    simp [placeMatrix, quadraticPlane]
    ring
  dsimp only
  rw [h₀, h₁, placeProductCoefficients_eval (diagonal_quadratic hRoot),
    placeProductCoefficients_eval (diagonal_quadratic hNeg)]
  constructor
  · rcases hMarked with h | h
    · have hz : ((6 - (3 + 8 * s) : ℤ) : ZMod p) = 0 := by push_cast; rw [h, sub_self]
      rw [mul_pow, show (6 - (3 + 8 * (s : R))) ^ (n + 1) = 0 by
        simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
          intCast_pow_succ_zero (n := n) hz, zero_mul]
    · have hz : ((8 - (3 + 8 * s) : ℤ) : ZMod p) = 0 := by push_cast; rw [h, sub_self]
      rw [mul_pow, show (8 - (3 + 8 * (s : R))) ^ (n + 1) = 0 by
        simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
          intCast_pow_succ_zero (n := n) hz, mul_zero]
  · apply (isUnit_of_reduction_ne_zero hp (Nat.succ_ne_zero n) _ ?_).pow
    simpa only [map_mul, map_sub, map_add, map_ofNat, map_neg, map_intCast, mul_neg, ← sub_eq_add_neg]
      using hOther

private theorem compatible_roots_with_residue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (s₀ : ℤ)
    (h₀ : (p : ℤ) ∣ s₀ ^ 2 + 1) :
    ∃ s : ℕ → ℤ, s 0 = s₀ ∧ ∀ n : ℕ,
      (p : ℤ) ^ (n + 1) ∣ s (n + 1) - s n ∧
      (s n : ZMod (p ^ (n + 1))) ^ 2 = -1 ∧ (s n : ZMod p) = (s₀ : ZMod p) := by
  obtain ⟨s, hs, h⟩ := compatible_square_roots_neg_one hp hp2 s₀ h₀
  have hMod (n : ℕ) : (s n : ZMod p) = (s₀ : ZMod p) := by
    induction n with
    | zero => rw [hs]
    | succ n ih =>
      have hd := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero n)).trans (h n).2
      have heq : (s (n + 1) : ZMod p) = (s n : ZMod p) := by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        obtain ⟨k, hk⟩ := hd
        exact ⟨-k, by linear_combination -hk⟩
      exact heq.trans ih
  refine ⟨s, hs, fun n ↦ ⟨(h n).2, ?_, hMod n⟩⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (s n ^ 2 + 1) (p ^ (n + 1))).mpr
    (by simpa only [Nat.cast_pow] using (h n).1)
  exact eq_neg_of_add_eq_zero_left (by simpa only [Int.cast_add, Int.cast_pow, Int.cast_one] using hz)

/-- The same two coefficients work above both rational primes at every
depth. The other diagonal is a unit in each local ring. -/
theorem placeProduct_at_73_and_89 :
    ∃ s t : ℕ → ℤ, s 0 = -27 ∧ t 0 = 34 ∧ ∀ n : ℕ,
      (73 : ℤ) ^ (n + 1) ∣ s (n + 1) - s n ∧
      (89 : ℤ) ^ (n + 1) ∣ t (n + 1) - t n ∧
      let c := placeProductCoefficients (n + 1)
      let M := placeMatrix (s n : ZMod (73 ^ (n + 1))) (quadraticPlane 3 8)
      let N := placeMatrix (t n : ZMod (89 ^ (n + 1))) (quadraticPlane 3 8)
      coefficientValue (M 0 0) c = 0 ∧ IsUnit (coefficientValue (M 1 1) c) ∧
      coefficientValue (N 0 0) c = 0 ∧ IsUnit (coefficientValue (N 1 1) c) := by
  have h73 : Nat.Prime 73 := by decide +kernel
  have h89 : Nat.Prime 89 := by decide +kernel
  obtain ⟨s, hs, hS⟩ := compatible_roots_with_residue h73 (by decide) (-27) (by decide +kernel)
  obtain ⟨t, ht, hT⟩ := compatible_roots_with_residue h89 (by decide) 34 (by decide +kernel)
  refine ⟨s, t, hs, ht, fun n ↦ ⟨(hS n).1, (hT n).1, ?_⟩⟩
  obtain ⟨hS₁, hS₂⟩ := placeProduct_at_level h73 (hS n).2.1
    (by rw [(hS n).2.2]; left; decide +kernel) (by rw [(hS n).2.2]; decide +kernel)
  obtain ⟨hT₁, hT₂⟩ := placeProduct_at_level h89 (hT n).2.1
    (by rw [(hT n).2.2]; right; decide +kernel) (by rw [(hT n).2.2]; decide +kernel)
  exact ⟨hS₁, hS₂, hT₁, hT₂⟩

private theorem norm_dvd_of_marked_zero {p r : ℕ} (s : ZMod (p ^ r)) {a b : ℤ}
    (hs : s ^ 2 = -1) (hZero : (a : ZMod (p ^ r)) + (b : ZMod (p ^ r)) * (3 + 8 * s) = 0) :
    (p : ℤ) ^ r ∣ affineSquaredNorm a b := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hNorm : (affineSquaredNorm a b : ZMod (p ^ r)) =
      ((a : ZMod (p ^ r)) + (b : ZMod (p ^ r)) * (3 + 8 * s)) *
      ((a : ZMod (p ^ r)) + (b : ZMod (p ^ r)) * (3 - 8 * s)) := by
    unfold affineSquaredNorm
    push_cast
    linear_combination (8 * (b : ZMod (p ^ r))) ^ 2 * hs
  rw [hNorm, hZero, zero_mul]

/-- Every selected prime contributes its full prescribed power to the
squared norm of the same affine reading. -/
theorem marked_prime_product_dvd_norm {a b : ℤ} (S : Finset ℕ) (r : ℕ → ℕ)
    (hPrime : ∀ p ∈ S, p.Prime) (s : ∀ p : ℕ, ZMod (p ^ r p))
    (hRoot : ∀ p ∈ S, s p ^ 2 = -1)
    (hZero : ∀ p ∈ S, (a : ZMod (p ^ r p)) + (b : ZMod (p ^ r p)) * (3 + 8 * s p) = 0) :
    (∏ p ∈ S, (p : ℤ) ^ r p) ∣ affineSquaredNorm a b := by
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (hPrime p hp) (hPrime q hq)).mpr hpq).isCoprime.pow_left.pow_right
  · intro p hp
    exact norm_dvd_of_marked_zero (s p) (hRoot p hp) (hZero p hp)

/-- Among nonzero affine readings, the simultaneous congruences force
at least the squared norm attained by `placeProductWeights`. -/
theorem marked_73_89_norm_lower_bound {r : ℕ} {a b : ℤ} (hNorm : 0 < affineSquaredNorm a b)
    (s : ZMod (73 ^ r)) (t : ZMod (89 ^ r)) (hs : s ^ 2 = -1) (ht : t ^ 2 = -1)
    (hZero73 : (a : ZMod (73 ^ r)) + (b : ZMod (73 ^ r)) * (3 + 8 * s) = 0)
    (hZero89 : (a : ZMod (89 ^ r)) + (b : ZMod (89 ^ r)) * (3 + 8 * t) = 0) :
    (73 * 89 : ℤ) ^ r ≤ affineSquaredNorm a b := by
  have hCoprime : IsCoprime (73 : ℤ) 89 := ⟨-39, 32, by norm_num⟩
  have hDiv73 := norm_dvd_of_marked_zero s hs hZero73
  have hDiv89 := norm_dvd_of_marked_zero t ht hZero89
  rw [mul_pow]
  exact Int.le_of_dvd hNorm ((hCoprime.pow_left.pow_right).mul_dvd hDiv73 hDiv89)

#print axioms placeProductWord_length
#print axioms placeProductCoefficients_eval
#print axioms placeProductWeights_norm
#print axioms placeProduct_at_73_and_89
#print axioms marked_prime_product_dvd_norm
#print axioms marked_73_89_norm_lower_bound

end FieldTarget.QuaternionPlaceMatrices
