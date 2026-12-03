import SexticCountExcursions
import PrimeHornConjugateBoundary
import DedekindDiscriminant23ThirtyOneCount

/-! Apply the existing field factorization, certified height count and
prime-area theorem to the actual chronological extrema on the same window. -/
namespace PrimeHorn.Triples
noncomputable section
open FieldTarget ArtinPrimitiveRootsConjecture SuperZetaResearch.LiuComparison
open SuperZeta.StirlingCorrection

/-- The linked rational Dirichlet proof supplies the base input of the old
height-31 equivalence. The remaining statement concerns the class factor. -/
theorem sexticRH_iff_high_class_nonzero :
    DedekindZetaRH Discriminant23GaloisField ↔ ∀ w : ℂ,
      1/2 < w.re → w.re ≤ 7/8 → 31 < w.im → discriminant23CharacterFold w ≠ 0 :=
  discriminant23_dedekindRH_iff_character_above_thirty_one
    ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)

/-- At the same right-of-line input a zero of the sextic gives a zero of
the class factor, via the ordered quaternion readout of its square. -/
theorem class_zero_at_field_zero {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) :
    discriminant23CharacterFold w = 0 := by
  let z : (Set.univ : Set ℂ) := ⟨w, Set.mem_univ w⟩
  have h := SuperZetaResearch.Discriminant23SplitMass.paintedSextic_quotient_eq_class_square
    ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
    (Equiv.refl (Set.univ : Set ℂ)) z hl hr
  rw [paintedCompletedQuotient_eq_ratio,
    (mixedThetaCompletedReading_zero_iff Discriminant23GaloisField w (by linarith) hr).mpr hz,
    zero_div] at h
  by_contra hn
  exact (pow_ne_zero 2 hn) h.symm

/-- A right-of-line field zero must survive both of the existing certified
exclusions. A signed Dottie disk containing the input also excludes it. -/
theorem field_zero_survives_exclusions {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) :
    31 < |w.im| ∧ w.re ≤ 7/8 ∧ ∀ n T, w ∈ Metric.closedBall
      (dottieScaledRightCenter T n) (dottieScaledRadius n) → ¬HasSexticDottieBoundary n T := by
  have hc := class_zero_at_field_zero hl hr hz
  refine ⟨lt_of_not_ge (fun h => hl.ne' (discriminant23_character_line_through_thirty_one
    (by linarith) hr h hc)), le_of_not_gt (fun h =>
      discriminant23_character_ne_zero_above_seven_eighths h hr hc), ?_⟩
  exact fun n T mem cert => sextic_boundary_excludes_disk cert mem hc

/-- An actual field zero at this specific real part forces a quantitative
rise and fall for each exponent below its horizontal displacement. -/
theorem field_zero_forces_quantified_excursions (P : PlaceChoices)
    {w : ℂ} {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) (hw : 1/2+η < w.re)
    (hr : w.re < 1) (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) :
    ∃ t : ℝ, ∀ U ≥ t,
      let V := (1+δ)*U
      let F := windowCount P U V
      let N := ⌈Real.exp V⌉₊
      let cost := Real.exp ((1/2+η)*U)/(4*(U+2))
      cost < maxExcursion F 1 N ∧ cost < maxExcursion F (-1) N := by
  have hc := class_zero_at_field_zero (by linarith) hr hz
  obtain ⟨t,ht⟩ := discriminant23_offline_zero_forces_both_prime_areas
    hη (by linarith : η < 1) hd hw hc
  refine ⟨max t 0,fun U hu => ?_⟩
  have hU : 0 ≤ U := (le_max_right t 0).trans hu
  let V := (1+δ)*U
  let F := windowCount P U V
  let N := ⌈Real.exp V⌉₊
  let D := min (maxExcursion F 1 N) (maxExcursion F (-1) N)
  have floor := ht U ((le_max_left t 0).trans hu)
  rw [← sextic_smaller_volume_eq_prime_area] at floor
  have ceil : sexticSmallerDiskVolume δ U ≤
      4*D*(U+2)*Real.exp (-(1/2:ℝ)*U) := actual_volume_closed_form P U δ hd.le hU
  have cancel : Real.exp (-(1/2:ℝ)*U)*Real.exp ((1/2:ℝ)*U) = 1 := by
    rw [← Real.exp_add,show -(1/2:ℝ)*U+(1/2:ℝ)*U=0 by ring,Real.exp_zero]
  have lt : Real.exp ((1/2+η)*U)/(4*(U+2)) < D := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*(U+2))).2
    calc Real.exp ((1/2+η)*U) = Real.exp (η*U)*Real.exp ((1/2:ℝ)*U) := by
           rw [← Real.exp_add]; congr 1; ring
         _ < (4*D*(U+2)*Real.exp (-(1/2:ℝ)*U))*Real.exp ((1/2:ℝ)*U) :=
           mul_lt_mul_of_pos_right (floor.trans_le ceil) (Real.exp_pos _)
         _ = D*(4*(U+2)) := by rw [mul_assoc (4*D*(U+2)),cancel]; ring
  exact lt_min_iff.mp lt

/-- One recurrent count bound at one exponent and width excludes every
zero to the right of the resulting vertical line, at every height. -/
theorem field_nonzero_of_recurrent_small_excursion (P : PlaceChoices)
    {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (recurrent : ∀ t : ℝ, ∃ U ≥ t,
      let V := (1+δ)*U
      let F := windowCount P U V
      let N := ⌈Real.exp V⌉₊
      min (maxExcursion F 1 N) (maxExcursion F (-1) N) ≤
        Real.exp ((1/2+η)*U)/(4*(U+2))) :
    ∀ w : ℂ, 1/2+η < w.re → w.re < 1 →
      mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
  intro w hw hr hz
  obtain ⟨t,force⟩ := field_zero_forces_quantified_excursions P hη hd hw hr hz
  obtain ⟨U,hu,small⟩ := recurrent t
  exact (not_lt_of_ge small) (lt_min (force U hu).1 (force U hu).2)

end
end PrimeHorn.Triples
#print axioms FieldTarget.discriminant23_character_counts_at_thirty_one
#print axioms FieldTarget.discriminant23_character_ne_zero_above_seven_eighths
#print axioms SuperZetaResearch.Discriminant23SplitMass.paintedSextic_quotient_eq_class_square
#print axioms PrimeHorn.sextic_boundary_excludes_disk
#print axioms FieldTarget.discriminant23_offline_zero_forces_both_prime_areas
#print axioms PrimeHorn.Triples.sexticRH_iff_high_class_nonzero
#print axioms PrimeHorn.Triples.class_zero_at_field_zero
#print axioms PrimeHorn.Triples.field_zero_survives_exclusions
#print axioms PrimeHorn.Triples.field_zero_forces_quantified_excursions
#print axioms PrimeHorn.Triples.field_nonzero_of_recurrent_small_excursion
