import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Twisting Liu's norm arrays by a character of the original norm-one
class group commutes with deletion at the auxiliary places. -/

namespace FieldTarget.LiuNormArray

open MonoidAlgebra

variable {R : Type*} [CommRing R] {C D : Type*} [CommGroup C] [CommGroup D]

/-- Multiply the coefficient at each class by the fixed character value. -/
noncomputable def twist (χ : C →* Rˣ) : R[C] →ₐ[R] R[C] :=
  lift R R[C] C
    (((algebraMap R R[C]).toMonoidHom.comp ((Units.coeHom R).comp χ)) * of R C)

@[simp] theorem twist_single (χ : C →* Rˣ) (g : C) (c : R) :
    twist χ (single g c) = single g (c * (χ g : R)) := by
  rw [twist, lift_single]
  change c • (algebraMap R R[C] (χ g : R) * single g 1) = _
  rw [← Algebra.smul_def, smul_smul, smul_single']
  simp

/-- Specialize the group ring at a unit-valued class character. -/
noncomputable def evaluate (ψ : C →* Rˣ) : R[C] →ₐ[R] R :=
  lift R R C ((Units.coeHom R).comp ψ)

@[simp] theorem evaluate_single (ψ : C →* Rˣ) (g : C) (c : R) :
    evaluate ψ (single g c) = c * (ψ g : R) := by
  rw [evaluate, lift_single]
  rfl

theorem twist_inverse (χ : C →* Rˣ) (Θ : R[C]) :
    twist χ⁻¹ (twist χ Θ) = Θ := by
  induction Θ using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c =>
    simp [MonoidHom.inv_apply, mul_assoc, ← Units.val_mul]

theorem evaluate_twist (χ ψ : C →* Rˣ) (Θ : R[C]) :
    evaluate ψ (twist χ Θ) = evaluate (χ * ψ) Θ := by
  induction Θ using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c => simp [MonoidHom.mul_apply, mul_assoc]

/-- The fixed character is pulled back along the map forgetting a level. -/
theorem mapDomain_twist (P : C →* D) (χ : D →* Rˣ) (Θ : R[C]) :
    mapDomainAlgHom R R P (twist (χ.comp P) Θ) =
      twist χ (mapDomainAlgHom R R P Θ) := by
  induction Θ using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => simp

noncomputable def eulerDeletionFactor (r : R) (a : Rˣ) (b : D) : R[D] :=
  (1 - single b (r * ↑a⁻¹)) * (1 - single b⁻¹ (r * ↑a))

theorem twist_eulerDeletionFactor (χ : D →* Rˣ) (r : R) (a : Rˣ) (b : D) :
    twist χ (eulerDeletionFactor r a b) =
      eulerDeletionFactor r (a * (χ b)⁻¹) b := by
  simp [eulerDeletionFactor, mul_inv_rev, mul_assoc, mul_comm]

/-- A fixed character of the old classes preserves the full Euler deletion
relation, including for the two exponents in the determinant norm. -/
theorem normDeletion_twist {H : Type*} (P : C →* D) (χ : D →* Rˣ)
    (Θold : R[D]) (Θnew : R[C]) (E : Finset H) (r : H → R) (a : Rˣ) (b : D)
    (h : mapDomainAlgHom R R P Θnew =
      Θold * ∏ j ∈ E, eulerDeletionFactor (r j) a b) :
    mapDomainAlgHom R R P (twist (χ.comp P) Θnew) =
      twist χ Θold * ∏ j ∈ E, eulerDeletionFactor (r j) (a * (χ b)⁻¹) b := by
  rw [mapDomain_twist, h, map_mul, map_prod]
  simp_rw [twist_eulerDeletionFactor]

/-- At a reference element where the fixed character is trivial, each
Euler factor, and hence the full local multiplier, is the original one. -/
theorem normDeletion_reference {H : Type*} (χ : D →* Rˣ) (E : Finset H)
    (r : H → R) (a : Rˣ) {b : D} (hb : χ b = 1) :
    twist χ (∏ j ∈ E, eulerDeletionFactor (r j) a b) =
      ∏ j ∈ E, eulerDeletionFactor (r j) a b := by
  rw [map_prod]
  simp_rw [twist_eulerDeletionFactor, hb, inv_one, mul_one]

private theorem cubic_value_sum [IsDomain R] {d : R} (hd : d ^ 3 = 1) (hne : d ≠ 1) :
    d ^ 2 + d + 1 = 0 := by
  have hFactor : (d - 1) * (d ^ 2 + d + 1) = 0 := by
    linear_combination hd
  exact (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hne)

/-- A cubic class orbit can change the augmentation even though the
individual coefficients are multiplied by units. -/
theorem cubic_augmentations [IsDomain R] (χ : C →* Rˣ) (g : C) (t : R)
    (hCube : (χ g : R) ^ 3 = 1) (hNontrivial : (χ g : R) ≠ 1) :
    let Θ : R[C] := single 1 (1 + t) + single g 1 + single (g ^ 2) 1
    evaluate 1 Θ = 3 + t ∧ evaluate 1 (twist χ Θ) = t := by
  have hSum := cubic_value_sum hCube hNontrivial
  have hOne : χ * (1 : C →* Rˣ) = χ := by
    ext x : 1
    simp [MonoidHom.mul_apply]
  dsimp only
  rw [evaluate_twist, hOne]
  constructor
  · simp
    ring
  · simp
    linear_combination hSum

/-- The uniform ratio bound for every allowed reference character applies
with the fixed twist included in the reference at the old level. -/
theorem normValuation_fixedClass {K V : Type*} [Field K] [Preorder V]
    (atNewLevel atOldLevel : (C →* Rˣ) → K) (v : K → V) (bound : V)
    (ν χ ξ : C →* Rˣ) (localGroups : Set C) (hχ : ∀ g ∈ localGroups, χ g = 1)
    (ε : ℤ) (j : ℕ)
    (hBound : ∀ ν₀ : C →* Rˣ, (∀ g ∈ localGroups, ν₀ g = ν g) →
      v (atNewLevel (ν₀ * (ξ ^ j) ^ ε) / atOldLevel ν₀) ≤ bound) :
    v (atNewLevel (ν * (χ * ξ ^ j) ^ ε) / atOldLevel (ν * χ ^ ε)) ≤ bound := by
  have hNum : ν * (χ * ξ ^ j) ^ ε = (ν * χ ^ ε) * (ξ ^ j) ^ ε := by
    ext g : 1
    simp only [MonoidHom.mul_apply, MonoidHom.zpow_apply]
    rw [mul_zpow, ← mul_assoc]
  rw [hNum]
  apply hBound
  intro g hg
  simp [hχ g hg, MonoidHom.mul_apply]

/-- Comparing all three reference characters makes the product of the
changes of reference equal to one. -/
theorem cubic_reference_product {K A : Type*} [Field K] [Monoid A]
    (f : A → K) (ν χ : A) (hχ : χ ^ 3 = 1)
    (h₀ : f ν ≠ 0) (h₁ : f (ν * χ) ≠ 0) (h₂ : f (ν * χ ^ 2) ≠ 0) :
    (f (ν * χ) / f ν) * (f (ν * χ ^ 2) / f (ν * χ)) *
      (f (ν * χ ^ 3) / f (ν * χ ^ 2)) = 1 := by
  rw [hχ, mul_one]
  field_simp

private theorem cubic_factors {S : Type*} [CommRing S] (x d : S)
    (hd : d ^ 3 = 1) (hs : d ^ 2 + d + 1 = 0) :
    (∏ j ∈ Finset.range 3, (1 - d ^ j * x)) = 1 - x ^ 3 := by
  simp [Finset.prod_range_succ]
  linear_combination (x ^ 2 - x) * hs + (x ^ 2 - x ^ 3) * hd

private theorem twist_pow_single (χ : D →* Rˣ) (b : D) (c : R) (n : ℕ) :
    twist (χ ^ n) (single b c) =
      (algebraMap R R[D] (χ b : R)) ^ n * single b c := by
  rw [twist_single, ← map_pow, ← Algebra.smul_def, smul_single']
  simp [mul_comm]

private theorem cubic_orbit_one_factor [IsDomain R] (χ : D →* Rˣ) {b : D} (c : R)
    (hd : χ b ^ 3 = 1) (hne : χ b ≠ 1) :
    (∏ j ∈ Finset.range 3, (1 - twist (χ ^ j) (single b c))) =
      1 - single (b ^ 3) (c ^ 3) := by
  have hCube : (χ b : R) ^ 3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hd
  have hNon : (χ b : R) ≠ 1 := fun h ↦ hne (Units.val_eq_one.mp h)
  have hSum := cubic_value_sum hCube hNon
  let f := algebraMap R R[D]
  have hCube' : f (χ b : R) ^ 3 = 1 := by rw [← map_pow, hCube, map_one]
  have hSum' : f (χ b : R) ^ 2 + f (χ b : R) + 1 = 0 := by
    rw [← map_pow, ← map_one f, ← map_add, ← map_add, hSum, map_zero]
  simp_rw [twist_pow_single]
  rw [cubic_factors _ _ hCube' hSum', single_pow]

private theorem cubic_orbit_deletion_of_nontrivial [IsDomain R]
    (χ : D →* Rˣ) (r : R) (a : Rˣ) {b : D}
    (hd : χ b ^ 3 = 1) (hne : χ b ≠ 1) :
    (∏ j ∈ Finset.range 3, twist (χ ^ j) (eulerDeletionFactor r a b)) =
      eulerDeletionFactor (r ^ 3) (a ^ 3) (b ^ 3) := by
  have hdInv : χ b⁻¹ ^ 3 = 1 := by simp [inv_pow, hd]
  have hneInv : χ b⁻¹ ≠ 1 := by simpa using hne
  simp only [eulerDeletionFactor, map_mul, map_sub, map_one, Finset.prod_mul_distrib]
  rw [cubic_orbit_one_factor χ _ hd hne, cubic_orbit_one_factor χ _ hdInv hneInv]
  simp [mul_pow, inv_pow]

open scoped Classical in
/-- The three orbit factors distinguish complete splitting from residue
degree three at a place of the cubic extension. -/
theorem cubic_orbit_deletion [IsDomain R] (χ : D →* Rˣ) (r : R) (a : Rˣ) {b : D}
    (hd : χ b ^ 3 = 1) :
    (∏ j ∈ Finset.range 3, twist (χ ^ j) (eulerDeletionFactor r a b)) =
      if χ b = 1 then eulerDeletionFactor r a b ^ 3
      else eulerDeletionFactor (r ^ 3) (a ^ 3) (b ^ 3) := by
  by_cases hb : χ b = 1
  · rw [ite_eq_left hb]
    have hTwist (j : ℕ) : twist (χ ^ j) (eulerDeletionFactor r a b) =
        eulerDeletionFactor r a b := by
      rw [twist_eulerDeletionFactor]
      simp [hb]
    simp_rw [hTwist]
    simp
  · rw [ite_eq_right hb]
    exact cubic_orbit_deletion_of_nontrivial χ r a hd hb

open scoped Classical in
/-- The sum of the orbit phases at a prime power is the regular cubic
trace. In degree one it is three times the complete-splitting indicator. -/
theorem cubic_orbit_prime_power [IsDomain R] {d : R} (hd : d ^ 3 = 1) (n : ℕ) :
    (∑ j ∈ Finset.range 3, d ^ (n * j)) = if d ^ n = 1 then 3 else 0 := by
  have hCube : (d ^ n) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 3, pow_mul, hd, one_pow]
  simp_rw [pow_mul]
  by_cases h : d ^ n = 1
  · simp [h]
  · rw [ite_eq_right h]
    simp [Finset.sum_range_succ]
    linear_combination cubic_value_sum hCube h

#print axioms twist_inverse
#print axioms evaluate_twist
#print axioms normDeletion_twist
#print axioms normDeletion_reference
#print axioms cubic_augmentations
#print axioms normValuation_fixedClass
#print axioms cubic_reference_product
#print axioms cubic_orbit_deletion
#print axioms cubic_orbit_prime_power

end FieldTarget.LiuNormArray
