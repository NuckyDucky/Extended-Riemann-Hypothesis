import PrimeHornRankArrivals

namespace FieldTarget.CylinderWindows

open PrimeHorn Finset SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField

abbrev TrianglePose := Equiv.Perm (Fin 3)

/-- Follow one fixed label from one pose to the next. The sign of the relative
permutation supplies the quadratic-subfield reading. -/
def cornerCoefficient (b a : TrianglePose) (i : Fin 3) : ℤ :=
  if Equiv.Perm.sign (a * b⁻¹) = 1 then (if a i = b i then -2 else 1) else 0

theorem one_corner_eq_trace (b a : TrianglePose) (i : Fin 3) :
    cornerCoefficient b a i = -s3StandardTrace (a * b⁻¹) := by
  have h : ∀ u v : TrianglePose, ∀ j : Fin 3,
      cornerCoefficient u v j = -s3StandardTrace (v * u⁻¹) := by decide +kernel
  exact h b a i

theorem one_corner_actual_prime (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) (i : Fin 3) :
    (cornerCoefficient (orderedPose (sexticStep P) p)
      (orderedPose (sexticStep P) (p+1)) i : ℝ) * Real.log p =
      discriminant23PrimeLogWeight p := by
  rw [one_corner_eq_trace, Int.cast_neg, ← sextic_path_weight P p]
  simp [pathLogWeight, hp, h23, readStep_on_path, orderedPose, mul_assoc]

/-- The even-step test can be read independently in the quadratic subfield. -/
theorem actual_step_even_iff_residue_degree_one (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) :
    Equiv.Perm.sign (sexticStep P p) = 1 ↔ (P p hp).lower.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let J := cutoffRationalPrime hp
  have hn : J.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  have h := discriminant23_sign_frobenius_pow_eq_one_iff J (hn.trans_ne h23)
    (P p hp).lower (P p hp).upper (P p hp).lower_over (P p hp).upper_over
    (discriminant23RationalFrobenius (P p hp).upper)
    (discriminant23RationalFrobenius_isArith (P p hp).upper) 1
  rw [sexticStep, dite_eq_left ⟨hp,h23⟩, Units.ext_iff]
  change discriminant23PermutationSign (discriminant23RationalFrobenius (P p hp).upper) = 1 ↔ _
  simpa only [pow_one, Nat.dvd_one] using h

/-- One moving corner among the quadratic-split primes earns three log units
against a baseline of two units for each quadratic-split prime. The identity
may be used on any finite unramified prime set, including an entire dyadic shell. -/
theorem shell_from_one_corner (P : PlaceChoices) (i : Fin 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 23) :
    (∑ p ∈ s, discriminant23PrimeLogWeight p) =
      3 * (∑ p ∈ s, if Equiv.Perm.sign (sexticStep P p) = 1 ∧
        orderedPose (sexticStep P) (p+1) i ≠ orderedPose (sexticStep P) p i
        then Real.log p else 0) -
      2 * (∑ p ∈ s, if Equiv.Perm.sign (sexticStep P p) = 1 then Real.log p else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hmem
  obtain ⟨hp, h23⟩ := hs p hmem
  rw [← one_corner_actual_prime P hp h23 i]
  have hstep : orderedPose (sexticStep P) (p+1) * (orderedPose (sexticStep P) p)⁻¹ =
      sexticStep P p := by simp [orderedPose, mul_assoc]
  rw [cornerCoefficient, hstep]
  by_cases h : Equiv.Perm.sign (sexticStep P p) = 1
  · by_cases hm : orderedPose (sexticStep P) (p+1) i = orderedPose (sexticStep P) p i <;>
      simp [h, hm]
    all_goals ring
  · simp [h]

/-- Number of fixed slots when Frobenius acts on a finite group by left translation. -/
def regularFixed {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) : ℕ :=
  (univ.filter fun x : G ↦ g * x = x).card

theorem regularFixed_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    regularFixed g = if g = 1 then Fintype.card G else 0 := by
  by_cases h : g = 1
  · subst g
    simp [regularFixed]
  · have hn (x : G) : g * x ≠ x := fun he ↦
      h (mul_right_cancel (by simpa using he : g * x = 1 * x))
    simp [regularFixed, h, hn]

/-- Relative splitting weights are differences of fixed-slot counts for the
quotient and upper regular actions, with each action using its own degree. -/
theorem relative_regular_slots {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (π : G →* H) (g : G) :
    (regularFixed (π g) : ℤ) - regularFixed g =
      (if π g = 1 then (Fintype.card H : ℤ) else 0) -
      (if g = 1 then (Fintype.card G : ℤ) else 0) := by
  simp only [regularFixed_eq, apply_ite Nat.cast, Nat.cast_zero]

/-- In the sextic the two regular actions give twice the three-root coefficient. -/
theorem sextic_relative_twice_corner (b a : TrianglePose) (i : Fin 3) :
    (if Equiv.Perm.sign (a * b⁻¹) = 1 then (2 : ℤ) else 0) -
      (if a * b⁻¹ = 1 then 6 else 0) = 2 * cornerCoefficient b a i := by
  have h : ∀ u v : TrianglePose, ∀ j : Fin 3,
      (if Equiv.Perm.sign (v * u⁻¹) = 1 then (2 : ℤ) else 0) -
      (if v * u⁻¹ = 1 then 6 else 0) = 2 * cornerCoefficient u v j := by decide +kernel
  exact h b a i

#print axioms one_corner_eq_trace
#print axioms one_corner_actual_prime
#print axioms actual_step_even_iff_residue_degree_one
#print axioms shell_from_one_corner
#print axioms regularFixed_eq
#print axioms relative_regular_slots
#print axioms sextic_relative_twice_corner

end FieldTarget.CylinderWindows
