import CubicWeilGroupedScale
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The split position action on the sextic coefficient lattice at three.
The scalar is explicit so the same support computation applies with the
chosen splitting character and square-root determinant factor. -/

namespace SuperZetaResearch.LiuComparison

open private split_cubic_lattice_mem dvd_mul_of_isUnit_iff from Discriminant23FiniteWeil
open private scaleCubicLabels_injective phase_sub_dvd_three third_defect_of_diagonal
  from CubicWeilGroupedScale

variable {R : Type*} [CommRing R]

abbrev CubicPosition (R : Type*) := R × R × R
abbrev CubicBoxResidues (R : Type*) [CommRing R] := R ⧸ Ideal.span {(3 : R)}

private def positionDefect (w : R) (y : CubicPosition R) : R :=
  y.2.2 - y.1 - (w + 1) * (y.2.1 - y.1)

/-- On the image of the lattice this residue identifies the translate of
the intersection. Its value on the scaled diagonal point for z is z mod 3. -/
noncomputable def cubicBoxAddress (w a b : R) : CubicPosition R →+ CubicBoxResidues R where
  toFun y := Ideal.Quotient.mk _ (Ring.inverse (cubicDiagonalDefect w a b 1) * positionDefect w y)
  map_zero' := by simp [positionDefect]
  map_add' x y := by
    change Ideal.Quotient.mk _ (_ * ((x.2.2 + y.2.2) - (x.1 + y.1) -
      (w + 1) * ((x.2.1 + y.2.1) - (x.1 + y.1)))) = _
    rw [show (x.2.2 + y.2.2) - (x.1 + y.1) - (w + 1) * ((x.2.1 + y.2.1) - (x.1 + y.1)) =
      positionDefect w x + positionDefect w y by unfold positionDefect; ring, mul_add, map_add]

private theorem diagonal_mem (w z : R) : (z, z, z) ∈ splitCubicLattice w :=
  (split_cubic_lattice_mem w _).mpr (by simp)

theorem cubic_box_address_diagonal {w a b : R} (hu : IsUnit (cubicDiagonalDefect w a b 1))
    (z : R) : cubicBoxAddress w a b (scaleCubicLabels a b 1 (z, z, z)) =
      Ideal.Quotient.mk _ z := by
  change Ideal.Quotient.mk _ (_ * positionDefect w _) = _
  rw [positionDefect, third_defect_of_diagonal, Ring.inverse_mul_cancel_left _ _ hu]

private theorem mem_on_image_iff_zero_address {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) {y : CubicPosition R}
    (hy : y ∈ (splitCubicLattice w).map (scaleCubicLabels a b 1)) :
    y ∈ splitCubicLattice w ↔ cubicBoxAddress w a b y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hi : IsUnit (Ring.inverse (cubicDiagonalDefect w a b 1)) := by
    rw [Ring.inverse_of_isUnit hu]
    exact hu.unit⁻¹.isUnit
  change _ ↔ Ideal.Quotient.mk _ (_ * positionDefect w _) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_mul_of_isUnit_iff hi]
  exact split_cubic_diagonal_mem_iff hw hu hx

/-- The actual translate of A ∩ D A. Allow any lift of the residue to R. -/
def groupedPositionCoset (w a b : R) (r : CubicBoxResidues R) : Set (CubicPosition R) :=
  {y | ∃ z : R, Ideal.Quotient.mk _ z = r ∧
    y - scaleCubicLabels a b 1 (z, z, z) ∈
      splitCubicLattice w ⊓ (splitCubicLattice w).map (scaleCubicLabels a b 1)}

theorem mem_grouped_position_coset {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) (r : CubicBoxResidues R)
    (y : CubicPosition R) :
    y ∈ groupedPositionCoset w a b r ↔
      y ∈ (splitCubicLattice w).map (scaleCubicLabels a b 1) ∧ cubicBoxAddress w a b y = r := by
  let DA := (splitCubicLattice w).map (scaleCubicLabels a b 1)
  have hdiag (z : R) : scaleCubicLabels a b 1 (z, z, z) ∈ DA :=
    ⟨(z, z, z), diagonal_mem w z, rfl⟩
  constructor
  · rintro ⟨z, rfl, h⟩
    refine ⟨(sub_add_cancel y _ ▸ DA.add_mem h.2 (hdiag z)), ?_⟩
    have hz := (mem_on_image_iff_zero_address hw hu h.2).mp h.1
    rwa [map_sub, sub_eq_zero, cubic_box_address_diagonal hu] at hz
  · rintro ⟨hy, he⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hd := DA.sub_mem hy (hdiag z)
    refine ⟨z, rfl, (mem_on_image_iff_zero_address hw hu hd).mpr ?_, hd⟩
    rw [map_sub, cubic_box_address_diagonal hu, he, sub_self]

/-- For unequal depths the correction to the third coordinate is read from
the first difference of the incoming ordered labels. -/
theorem grouped_address_correction {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) {x : CubicPosition R} (hx : x ∈ splitCubicLattice w) :
    cubicBoxAddress w a b (scaleCubicLabels a b 1 x) =
      Ideal.Quotient.mk _ (x.2.2 + Ring.inverse (cubicDiagonalDefect w a b 1) *
        ((a - b) * (x.2.1 - x.1))) := by
  let β := cubicDiagonalDefect w a b 1
  have hraw : positionDefect w (scaleCubicLabels a b 1 x) -
      (β * x.2.2 + (a-b) * (x.2.1 - x.1)) =
      ((w+1)*b-w*a) * positionDefect w x := by
    change 1*x.2.2 - a*x.1 - (w+1)*(b*x.2.1 - a*x.1) -
      ((1-(w+1)*b+w*a) * x.2.2 + (a-b)*(x.2.1-x.1)) = _
    unfold positionDefect
    linear_combination (a-b) * (x.1-x.2.1) * hw
  have herr : (3 : R) ∣ positionDefect w (scaleCubicLabels a b 1 x) -
      (β * x.2.2 + (a-b) * (x.2.1-x.1)) := by
    rw [hraw]
    exact dvd_mul_of_dvd_right ((split_cubic_lattice_mem w x).mp hx).2 _
  change Ideal.Quotient.mk _ (Ring.inverse β * _) = _
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  have h := dvd_mul_of_dvd_right herr (Ring.inverse β)
  rwa [mul_sub, mul_add, Ring.inverse_mul_cancel_left _ _ hu] at h

/-- The least scalar denominator of the grouped position representative.
This is a statement about inclusion of whole lattices. -/
theorem grouped_position_clearing_iff {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) (s : R) :
    (∀ x ∈ splitCubicLattice w,
      scaleCubicLabels s s s (scaleCubicLabels a b 1 x) ∈ splitCubicLattice w) ↔ (3 : R) ∣ s := by
  constructor
  · intro h
    have h3 := ((split_cubic_lattice_mem w _).mp (h (1,1,1) (diagonal_mem w 1))).2
    change (3 : R) ∣ s*(1*1) - s*(a*1) - (w+1)*(s*(b*1)-s*(a*1)) at h3
    apply (dvd_mul_of_isUnit_iff hu).mp
    convert h3 using 1
    unfold cubicDiagonalDefect
    ring
  · intro hs x _
    let y := scaleCubicLabels a b 1 x
    apply (split_cubic_lattice_mem w _).mpr
    change (w-1 ∣ s*y.2.1 - s*y.1) ∧ (3 : R) ∣ s*y.2.2 - s*y.1 - (w+1)*(s*y.2.1 - s*y.1)
    constructor
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_left ((phase_sub_dvd_three hw).trans hs) _
    · convert dvd_mul_of_dvd_left hs (positionDefect w y) using 1
      unfold positionDefect
      ring

/-- An integral source and target relabelling cannot turn this representative
into an endomorphism of A when three is a nonunit. -/
theorem grouped_double_coset_leaves_lattice {w a b : R}
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) (h3 : ¬ (3 : R) ∣ 1)
    (left right : CubicPosition R ≃+ CubicPosition R)
    (hl : ∀ y, left y ∈ splitCubicLattice w ↔ y ∈ splitCubicLattice w)
    (hr : ∀ x, right x ∈ splitCubicLattice w ↔ x ∈ splitCubicLattice w) :
    ∃ x ∈ splitCubicLattice w, left (scaleCubicLabels a b 1 (right x)) ∉ splitCubicLattice w := by
  let onePos : CubicPosition R := (1,1,1)
  have hdiag : onePos ∈ splitCubicLattice w := diagonal_mem w 1
  refine ⟨right.symm onePos, (hr _).mp (by simpa using hdiag), ?_⟩
  rw [right.apply_symm_apply, hl]
  intro h
  apply h3
  have hdiv := ((split_cubic_lattice_mem w _).mp h).2
  rw [third_defect_of_diagonal, dvd_mul_of_isUnit_iff hu] at hdiv
  exact hdiv

section PositionAction

variable {C : Type*} [CommRing C]

/-- Position dilation with the specified scalar. Integral diagonal
representatives have image in R³. Extend by zero off that image. -/
noncomputable def splitPositionAction {X : Type*} (g : X → X) (s : C) (f : X → C) (y : X) : C :=
  s * Function.extend g f (fun _ => 0) y

theorem split_position_action_comp {X : Type*} (g h : X → X) (hg : Function.Injective g)
    (hh : Function.Injective h) (s t : C) (f : X → C) :
    splitPositionAction (g ∘ h) (s*t) f = splitPositionAction g s (splitPositionAction h t f) := by
  funext y
  by_cases hy : ∃ x, g x = y
  · obtain ⟨x, rfl⟩ := hy
    unfold splitPositionAction
    rw [hh.extend_comp hg, hg.extend_apply, hg.extend_apply]
    exact mul_assoc s t _
  · have hgh : ¬∃ x, (g ∘ h) x = y := fun ⟨x, hx⟩ => hy ⟨h x, hx⟩
    simp only [splitPositionAction, Function.extend_apply' _ _ _ hgh,
      Function.extend_apply' _ _ _ hy, mul_zero]

/-- Unit-scaled transport preserves and detects every pointwise ideal bound,
in particular every power of a coefficient prime. -/
theorem split_position_action_ideal_iff {X : Type*} {g : X → X} (hg : Function.Injective g)
    {s : C} (hs : IsUnit s) (I : Ideal C) (f : X → C) :
    (∀ y, splitPositionAction g s f y ∈ I) ↔ ∀ x, f x ∈ I := by
  constructor
  · intro h x
    have hx := h (g x)
    rw [splitPositionAction, hg.extend_apply] at hx
    obtain ⟨u, rfl⟩ := hs
    simpa [← mul_assoc] using I.mul_mem_left (↑u⁻¹ : C) hx
  · intro h y
    by_cases hy : ∃ x, g x = y
    · obtain ⟨x, rfl⟩ := hy
      simpa only [splitPositionAction, hg.extend_apply] using I.mul_mem_left s (h x)
    · simpa only [splitPositionAction, Function.extend_apply' _ _ _ hy, mul_zero] using I.zero_mem

open scoped Classical in
/-- Pointwise reconstruction on the original position space, allowing a
different coefficient on each residue class. -/
theorem grouped_vacuum_coset_sum [IsDomain R] {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1)) (ha : a ≠ 0) (hb : b ≠ 0)
    [Fintype (CubicBoxResidues R)] (s : C) (tag : CubicBoxResidues R → C) (y : CubicPosition R) :
    let D := scaleCubicLabels a b 1
    splitPositionAction D s
      (fun x => if x ∈ splitCubicLattice w then tag (cubicBoxAddress w a b (D x)) else 0) y =
      ∑ r, if y ∈ groupedPositionCoset w a b r then s * tag r else 0 := by
  classical
  let D := scaleCubicLabels a b 1
  have hi : Function.Injective D := scaleCubicLabels_injective ha hb one_ne_zero
  dsimp only
  simp_rw [mem_grouped_position_coset hw hu]
  by_cases hyr : ∃ x, D x = y
  · obtain ⟨x, rfl⟩ := hyr
    change s * Function.extend D _ (fun _ => 0) (D x) = _
    rw [hi.extend_apply]
    have hm : D x ∈ (splitCubicLattice w).map D ↔ x ∈ splitCubicLattice w := by
      exact ⟨fun ⟨v, hv, he⟩ => hi he ▸ hv, fun hx => ⟨x, hx, rfl⟩⟩
    by_cases hx : x ∈ splitCubicLattice w
    · simp [D, hx, hm.mpr hx]
    · simp [D, hx, mt hm.mp hx]
  · have hn : y ∉ (splitCubicLattice w).map D := fun ⟨v, _, he⟩ => hyr ⟨v, he⟩
    simp [splitPositionAction, D, Function.extend_apply' _ _ _ hyr, hn]

end PositionAction
end SuperZetaResearch.LiuComparison

#print axioms SuperZetaResearch.LiuComparison.cubic_box_address_diagonal
#print axioms SuperZetaResearch.LiuComparison.mem_grouped_position_coset
#print axioms SuperZetaResearch.LiuComparison.grouped_address_correction
#print axioms SuperZetaResearch.LiuComparison.grouped_position_clearing_iff
#print axioms SuperZetaResearch.LiuComparison.grouped_double_coset_leaves_lattice
#print axioms SuperZetaResearch.LiuComparison.split_position_action_comp
#print axioms SuperZetaResearch.LiuComparison.split_position_action_ideal_iff
#print axioms SuperZetaResearch.LiuComparison.grouped_vacuum_coset_sum
