/- Scoped finite-count supplier for the Dottie certificate integration.
Original: validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23NineteenHalvesBand.lean
Commit: 388230f992d2b49255e26b648716bc497be9a781
Git blob: 247dbe044ee028c6b5e3bc3baf2dea22d09af7e5
Only downstream global-RH equivalence declarations and their inspection
commands are omitted. All retained declaration statements and proof bodies
are byte-for-byte original. See provenance.json for exact retained ranges.
Necessary analytic suppliers, including the seven-eighths nonvanishing
argument, remain in the import closure and are subject to the axiom gate.
-/

import ComplexStripSingleZero
import ComplexStripCrossingCount
import DedekindDiscriminant23NineteenHalvesSigns
import DedekindDiscriminant23EightBand

/-! The third crossing and complete character count through height 19/2. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Set

noncomputable section

theorem discriminant23_crossing_between_eight_and_nineteen_halves :
    ∃ t ∈ Ioo (67 / 8 : ℝ) 9,
      analyticOrderNatAt discriminant23CharacterFold ⟨1 / 2, t⟩ = 1 ∧
      ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im ∈ Icc (8 : ℝ) (19 / 2) →
        (discriminant23CharacterFold w = 0 ↔ w = ⟨1 / 2, t⟩) := by
  refine strip_zero_unique_of_signed_core discriminant23CharacterFold_differentiable
    (l := 1 / 4) (r := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num)
    (fun _ hr ht ↦ discriminant23_nineteenHalves_below_positive hr ht)
    (fun _ hr ht ↦ discriminant23_nineteenHalves_above_negative hr ht)
    ?_ (fun _ hr ht ↦ discriminant23_nineteenHalves_slope_positive hr ht)
    (fun t _ ↦ discriminant23_characterFold_im_eq_zero_on_line (w := ⟨1 / 2, t⟩) rfl)
  intro w hr ht hZero
  constructor
  · by_contra! h
    have hSign := discriminant23_nineteenHalves_left_negative ⟨hr.1, h.le⟩ ht
    rw [hZero, Complex.zero_im] at hSign
    exact (lt_irrefl _ hSign)
  · by_contra! h
    have hSign := discriminant23_nineteenHalves_right_positive ⟨h.le, hr.2⟩ ht
    rw [hZero, Complex.zero_im] at hSign
    exact (lt_irrefl _ hSign)

theorem discriminant23_character_counts_at_nineteen_halves :
    discriminant23CharacterCountingFunction.stripZeroCount (19 / 2) (fun _ ↦ True) = 6 ∧
      discriminant23CharacterCountingFunction.stripZeroCount (19 / 2)
        (fun w ↦ w.re = 1 / 2) = 6 := by
  obtain ⟨t, ht, hSimple, hUnique⟩ := discriminant23_crossing_between_eight_and_nineteen_halves
  have hCount (P : ℂ → Prop) (hP : ∀ w : ℂ, w.re = 1 / 2 → P w) :
      discriminant23CharacterCountingFunction.stripZeroCount (19 / 2) P =
        discriminant23CharacterCountingFunction.stripZeroCount 8 P + 2 :=
    discriminant23CharacterCountingFunction.stripZeroCount_add_reflected_crossing
      (by norm_num) (by linarith only [ht.1]) (by linarith only [ht.2])
      discriminant23_characterFold_one_sub
      (fun w hw hi ↦ hUnique w (Ioo_subset_Icc_self hw) ⟨hi.1.le, hi.2⟩) hSimple P hP
  constructor
  · rw [hCount _ (fun _ _ ↦ trivial), discriminant23_character_counts_at_eight.1]
  · rw [hCount _ (fun _ h ↦ h), discriminant23_character_counts_at_eight.2]

theorem discriminant23_field_counts_at_nineteen_halves_add_twelve :
    (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount (19 / 2)
        (fun _ ↦ True) =
        (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount
          (19 / 2) (fun _ ↦ True) + 12 ∧
      (mixedThetaCountingFunction Discriminant23GaloisField).stripZeroCount (19 / 2)
        (fun w ↦ w.re = 1 / 2) =
        (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type)).stripZeroCount
          (19 / 2) (fun w ↦ w.re = 1 / 2) + 12 := by
  constructor
  · rw [discriminant23_stripZeroCount_eq_base_add_character,
        discriminant23_character_counts_at_nineteen_halves.1]
  · rw [discriminant23_stripZeroCount_eq_base_add_character,
        discriminant23_character_counts_at_nineteen_halves.2]

#check @discriminant23_character_counts_at_nineteen_halves
#check @discriminant23_field_counts_at_nineteen_halves_add_twelve
#print axioms discriminant23_crossing_between_eight_and_nineteen_halves
#print axioms discriminant23_character_counts_at_nineteen_halves
#print axioms discriminant23_field_counts_at_nineteen_halves_add_twelve

end
end FieldTarget
