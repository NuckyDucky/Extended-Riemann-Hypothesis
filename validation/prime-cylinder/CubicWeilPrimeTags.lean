import CubicWeilGroupedVacuum
import DyadicPrimeBox
import Batteries.Tactic.OpenPrivate

/-! Compare the rule which scales the first two positions by the rational
prime itself against two Frobenius coefficients in the same moving box. -/

namespace SuperZetaResearch.LiuComparison

open private split_cubic_lattice_mem from Discriminant23FiniteWeil

variable {R : Type*} [CommRing R]

private theorem grouped_unit_image_le {w : R} (hw : w ^ 2 + w + 1 = 0) {s t : Rˣ}
    (hst : Ideal.Quotient.mk (Ideal.span {(3 : R)}) (s : R) = Ideal.Quotient.mk _ (t : R)) :
    (splitCubicLattice w).map (scaleCubicLabels (s : R) s 1) ≤
      (splitCubicLattice w).map (scaleCubicLabels (t : R) t 1) := by
  let v := (↑t⁻¹ : R) * s
  have hv : Ideal.Quotient.mk (Ideal.span {(3 : R)}) v = 1 := by
    rw [show v = (↑t⁻¹ : R) * s from rfl, map_mul, hst, ← map_mul]
    simp
  have hv3 : (3 : R) ∣ 1 - v := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_sub, map_one, hv, sub_self]
  have hpres : (v,v,1) ∈ splitCubicLattice w := (split_cubic_lattice_mem w _).mpr (by simpa using hv3)
  have hmap := (split_cubic_scaling_preserves_iff hw).mpr hpres
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨scaleCubicLabels v v 1 x, hmap hx, ?_⟩
  simp [scaleCubicLabels, v, ← mul_assoc]

/-- Congruent unit scalings give exactly the same image lattice. -/
theorem grouped_unit_image_eq {w : R} (hw : w ^ 2 + w + 1 = 0) {s t : Rˣ}
    (hst : Ideal.Quotient.mk (Ideal.span {(3 : R)}) (s : R) = Ideal.Quotient.mk _ (t : R)) :
    (splitCubicLattice w).map (scaleCubicLabels (s : R) s 1) =
      (splitCubicLattice w).map (scaleCubicLabels (t : R) t 1) :=
  le_antisymm (grouped_unit_image_le hw hst) (grouped_unit_image_le hw hst.symm)

private theorem equal_scale_coset {w t : R} (hw : w ^ 2 + w + 1 = 0)
    (ht : IsUnit (cubicDiagonalDefect w t t 1)) (r : CubicBoxResidues R) (y : CubicPosition R) :
    y ∈ groupedPositionCoset w t t r ↔ y ∈ (splitCubicLattice w).map (scaleCubicLabels t t 1) ∧
      Ideal.Quotient.mk _ y.2.2 = r := by
  rw [mem_grouped_position_coset hw ht, and_congr_right_iff]
  rintro ⟨x,hx,rfl⟩
  rw [grouped_address_correction hw ht hx]
  simp [scaleCubicLabels]

/-- In residue characteristic three the rational scalars 47 and 59 yield
identical labelled cosets at every residue, with different sextic weights. -/
theorem primes_47_59_same_local_labels [IsLocalRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (h3 : (3 : R) ∈ IsLocalRing.maximalIdeal R) :
    (∀ r : CubicBoxResidues R, groupedPositionCoset w 47 47 r = groupedPositionCoset w 59 59 r) ∧
    (PrimeHorn.cubicMove 47).coefficient = 1 ∧ (PrimeHorn.cubicMove 59).coefficient = -2 := by
  have hunit (v : R) : IsUnit (1 - 3*v) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).mp
      ((IsLocalRing.maximalIdeal R).mul_mem_right v h3))
  have h47 : IsUnit (47 : R) := by convert (hunit 16).neg using 1; ring
  have h59 : IsUnit (59 : R) := by convert (hunit 20).neg using 1; ring
  have hu47 : IsUnit (cubicDiagonalDefect w 47 47 1) := by
    convert (hunit (-15)).neg using 1; unfold cubicDiagonalDefect; ring
  have hu59 : IsUnit (cubicDiagonalDefect w 59 59 1) := by
    convert (hunit (-19)).neg using 1; unfold cubicDiagonalDefect; ring
  have he : Ideal.Quotient.mk (Ideal.span {(3 : R)}) (47 : R) = Ideal.Quotient.mk _ 59 := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ⟨-4, by ring⟩
  have hmap := grouped_unit_image_eq hw (s := h47.unit) (t := h59.unit) (by simpa using he)
  simp only [IsUnit.unit_spec] at hmap
  refine ⟨fun r => ?_, by decide +kernel, by decide +kernel⟩
  ext y
  rw [equal_scale_coset hw hu47, equal_scale_coset hw hu59, hmap]

end SuperZetaResearch.LiuComparison

#print axioms SuperZetaResearch.LiuComparison.grouped_unit_image_eq
#print axioms SuperZetaResearch.LiuComparison.primes_47_59_same_local_labels
