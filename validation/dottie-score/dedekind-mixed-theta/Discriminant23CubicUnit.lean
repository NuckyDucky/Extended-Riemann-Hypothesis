import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SuperZetaResearch.LiuComparison

section CubicCoordinates

variable {R : Type*} [CommRing R]

/-- The cubic eigenline coordinates have matching residues at the prime over 3. -/
theorem eigenline_coordinates_image {w x y : R} :
    (∃ a b : R, x = -a - w * b ∧ y = -a - w ^ 2 * b) ↔
      w - w ^ 2 ∣ x - y := by
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨-b, by ring⟩
  · rintro ⟨t, ht⟩
    refine ⟨-y + w ^ 2 * t, -t, ?_, by ring⟩
    linear_combination ht

/-- The two coordinates carry the exact positive root Gram pairing. -/
theorem eigenline_coordinates_pairing (a b a' b' : R) {w : R}
    (hw : w ^ 2 + w + 1 = 0) :
    (-a - w * b) * (-a' - w ^ 2 * b') +
        (-a - w ^ 2 * b) * (-a' - w * b') =
      (2 * a - b) * a' + (2 * b - a) * b' := by
  have hcube : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  linear_combination (a * b' + a' * b) * hw + 2 * b * b' * hcube

/-- When conjugation fixes the first root, it fixes the normalized eigenvector
numerator while exchanging the other roots and the cube roots of unity. -/
theorem marked_conjugation_fixes_eigenvector_numerator (a b w : R) :
    (w ^ 2 - 1) * a + (w ^ 2 - w) * (-a - b) =
      (w - 1) * a + (w - w ^ 2) * b := by
  ring

theorem root_cycle_eigenvector_numerator (a b w : R) (hw : w ^ 3 = 1) :
    (w - 1) * b + (w - w ^ 2) * (-a - b) =
      w * ((w - 1) * a + (w - w ^ 2) * b) := by
  linear_combination b * hw

theorem eigenvector_numerators_reconstruct (a b : R) {w : R}
    (hw : w ^ 2 + w + 1 = 0) :
    let u := (w - 1) * a + (w - w ^ 2) * b;
    let v := (w ^ 2 - 1) * a + (w ^ 2 - w) * b;
    -(u + v) = 3 * a ∧ -(w * u + w ^ 2 * v) = 3 * b := by
  dsimp
  have hc : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hs : w ^ 4 = w := by linear_combination w * hc
  constructor
  · linear_combination -a * hw
  · linear_combination 2 * b * hc - b * hw - (a + b) * hs

/-- Recover the two symmetric coefficients from the Fourier coordinates. -/
theorem cubic_symmetric_coefficients (u v w z : R) (hs : w + z = -1) (hp : w * z = 1) :
    let a := -(u + v)
    let b := -(w * u + z * v)
    let c := -(z * u + w * v)
    a * b + b * c + c * a = -3 * u * v ∧
      a * b * c = -(u ^ 3 + v ^ 3) := by
  dsimp
  have hbc : (w * u + z * v) * (z * u + w * v) = u ^ 2 + v ^ 2 - u * v := by
    calc
      _ = w * z * (u ^ 2 + v ^ 2) + ((w + z) ^ 2 - 2 * (w * z)) * u * v := by ring
      _ = _ := by
        rw [hs, hp]
        ring
  constructor
  · calc
      _ = (u + v) ^ 2 * (w + z) + (w * u + z * v) * (z * u + w * v) := by ring
      _ = _ := by
        rw [hs, hbc]
        ring
  · calc
      _ = -(u + v) * ((w * u + z * v) * (z * u + w * v)) := by ring
      _ = _ := by
        rw [hbc]
        ring

/-- Integral coordinates for the quadratic unit and its inverse. -/
theorem reflected_unit_norm {b : R} (hb : b ^ 2 - b - 17 = 0) :
    (11 + 3 * b) * (14 - 3 * b) = 1 := by
  linear_combination -9 * hb

end CubicCoordinates

/-- The cube of the normalized eigenvector ratio is the discriminant 69 unit,
up to taking its inverse. -/
theorem eigenvector_ratio_cubic_unit {F : Type*} [Field F] [CharZero F] {u v : F}
    (hp : u * v = 1 / 3) (hs : u ^ 3 + v ^ 3 = -1) :
    ((u / v) ^ 3) ^ 2 - 25 * (u / v) ^ 3 + 1 = 0 := by
  have hv : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at hp
    norm_num at hp
  have hp3 : u ^ 3 * v ^ 3 = 1 / 27 := by
    rw [← mul_pow, hp]
    norm_num
  have hpoly : u ^ 6 - 25 * (u ^ 3 * v ^ 3) + v ^ 6 = 0 := by
    calc
      _ = (u ^ 3 + v ^ 3) ^ 2 - 27 * (u ^ 3 * v ^ 3) := by ring
      _ = _ := by
        rw [hs, hp3]
        norm_num
  rw [div_pow]
  field_simp [hv]
  linear_combination hpoly

theorem eigenvector_ratio_closed_form {F : Type*} [Field F] [CharZero F] {u v s : F}
    (hp : u * v = 1 / 3) (hs : u ^ 3 + v ^ 3 = -1) (hdisc : s ^ 2 = 69) :
    (u / v) ^ 3 = (25 + 3 * s) / 2 ∨ (u / v) ^ 3 = (25 - 3 * s) / 2 := by
  have hpoly := eigenvector_ratio_cubic_unit hp hs
  have hfactor :
      ((u / v) ^ 3 - (25 + 3 * s) / 2) * ((u / v) ^ 3 - (25 - 3 * s) / 2) = 0 := by
    linear_combination hpoly - (9 / 4) * hdisc
  rcases mul_eq_zero.mp hfactor with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

#print axioms eigenline_coordinates_image
#print axioms eigenline_coordinates_pairing
#print axioms marked_conjugation_fixes_eigenvector_numerator
#print axioms root_cycle_eigenvector_numerator
#print axioms eigenvector_numerators_reconstruct
#print axioms cubic_symmetric_coefficients
#print axioms reflected_unit_norm
#print axioms eigenvector_ratio_cubic_unit
#print axioms eigenvector_ratio_closed_form

end SuperZetaResearch.LiuComparison
