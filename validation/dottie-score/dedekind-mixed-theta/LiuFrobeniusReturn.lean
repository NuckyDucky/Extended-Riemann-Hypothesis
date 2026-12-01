import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Action.Basic

namespace SuperZetaResearch.LiuComparison

section Group

variable {J G A : Type*} [Group J] [Group G] [CommGroup A]

/-- Arithmetic Frobenius acts on the already conjugated coefficient. -/
theorem identity_fiber_return_iff (π : J →* G) {c g τ : J}
    (hτ : π τ = 1) (hc : c * c = 1) (j : ℕ) :
    π (g ^ j * c * τ) = 1 ↔ (π g) ^ j = π c := by
  have hπc : π c * π c = 1 := by
    rw [← map_mul, hc, map_one]
  rw [map_mul, map_mul, map_pow, hτ, mul_one]
  constructor
  · intro h
    calc
      (π g) ^ j = ((π g) ^ j * π c) * π c := by rw [mul_assoc, hπc, mul_one]
      _ = π c := by rw [h, one_mul]
  · intro h
    rw [h, hπc]

theorem identity_fiber_return_depths (π : J →* G) {c g τ : J}
    (hτ : π τ = 1) (hc : c * c = 1) {e : ℕ} (he : (π g) ^ e = π c) (j : ℕ) :
    π (g ^ j * c * τ) = 1 ↔ j ≡ e [MOD orderOf (π g)] := by
  rw [identity_fiber_return_iff π hτ hc, ← he, pow_eq_pow_iff_modEq]

/-- The large-weight fiber in Liu's (8) is hit at an ordinary Frobenius return. -/
theorem hits_high_weight_of_identity_fiber (π : J →* G) {c g τ : J}
    (hτ : π τ = 1) (j : ℕ) :
    π (g ^ j * c * τ) = π c ↔ (π g) ^ j = 1 := by
  rw [map_mul, map_mul, map_pow, hτ, mul_one]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul]

/-- In Liu's (9), a return from the large-weight fiber uses the marked power. -/
theorem high_weight_return_iff (π : J →* G) {c g τ : J}
    (hτ : π τ = π c) (hc : c * c = 1) (j : ℕ) :
    π (g ^ j * c * τ) = π c ↔ (π g) ^ j = π c := by
  have hπc : π c * π c = 1 := by rw [← map_mul, hc, map_one]
  rw [map_mul, map_mul, map_pow, hτ, mul_assoc, hπc, mul_one]

theorem high_weight_return_conjugate_frobenius_iff (π : J →* G) {c g τ : J}
    (hτ : π τ = π c) (hc : c * c = 1) (j : ℕ) :
    π ((c * g * c) ^ j * c * τ) = π c ↔ π (g ^ j * c * τ) = π c := by
  rw [high_weight_return_iff π hτ hc, high_weight_return_iff π hτ hc]
  have hπc : π c * π c = 1 := by rw [← map_mul, hc, map_one]
  have hi : (π c)⁻¹ = π c := by
    calc
      (π c)⁻¹ = (π c)⁻¹ * (π c * π c) := by rw [hπc, mul_one]
      _ = π c := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hconj : π (c * g * c) = (MulAut.conj (π c)) (π g) := by
    simp only [map_mul, MulAut.conj_apply, hi]
  have hfix : (MulAut.conj (π c)) (π c) = π c := by simp
  rw [hconj, ← map_pow]
  calc
    ((MulAut.conj (π c)) ((π g) ^ j) = π c) ↔
        (MulAut.conj (π c)) ((π g) ^ j) = (MulAut.conj (π c)) (π c) := by rw [hfix]
    _ ↔ _ := (MulAut.conj (π c)).injective.eq_iff

/-- Joint restriction to the working Galois field and an abelian field
detects commutation. -/
theorem commute_of_restrictions (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J => (π x, ab x)))
    {c g : J} (h : Commute (π c) (π g)) : Commute c g := by
  change c * g = g * c
  apply hjoint
  refine Prod.ext ?_ ?_
  · simpa only [map_mul] using h.eq
  · simp only [map_mul, mul_comm]

/-- The Frobenius and conjugation commute at every actual return. -/
theorem commute_of_identity_fiber_return (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J => (π x, ab x)))
    {c g τ : J} (hτ : π τ = 1) (hc : c * c = 1) {j : ℕ}
    (hreturn : π (g ^ j * c * τ) = 1) : Commute c g := by
  have hp := (identity_fiber_return_iff π hτ hc j).mp hreturn
  apply commute_of_restrictions π ab hjoint
  rw [← hp]
  exact (Commute.refl (π g)).pow_left j

/-- Both weight fibers consist of embeddings commuting with the mark. -/
theorem commute_on_weight_fibers (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J => (π x, ab x)))
    {c τ : J} (hτ : π τ = 1 ∨ π τ = π c) : Commute c τ := by
  apply commute_of_restrictions π ab hjoint
  rcases hτ with h | h
  · rw [h]
    exact Commute.one_right _
  · rw [h]

theorem same_step_on_weight_fibers (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J => (π x, ab x)))
    {c g τ : J} (hτ : π τ = 1 ∨ π τ = π c) (j : ℕ) :
    g ^ j * c * τ = g ^ j * τ * c := by
  rw [mul_assoc, (commute_on_weight_fibers π ab hjoint hτ).eq, ← mul_assoc]

theorem odd_power_of_commuting_marks {c g : J}
    (hc : c * c = 1) (h : Commute c g) (k : ℕ) :
    (c * g) ^ (2 * k + 1) = g ^ (2 * k + 1) * c := by
  have hcpow : c ^ (2 * k + 1) = c := by
    rw [pow_succ, pow_mul, pow_two, hc, one_pow, one_mul]
  rw [h.mul_pow, hcpow]
  exact (h.pow_right _).eq

private theorem involution_even_power {c : J} (hc : c * c = 1)
    {j : ℕ} (he : Even j) : c ^ j = 1 := by
  obtain ⟨k, hk⟩ := he
  rw [hk, ← two_mul, pow_mul, pow_two, hc, one_pow]

/-- When a colliding place has split conjugates, the old local cycle
has the full Frobenius order. -/
theorem orderOf_compound_at_split_return {c g : J} (hc : c * c = 1)
    (h : Commute c g) (hout : ∀ j : ℕ, g ^ j ≠ c)
    (he : Even (orderOf g)) : orderOf (c * g) = orderOf g := by
  apply orderOf_eq_orderOf_iff.mpr
  intro j
  constructor
  · intro hp
    rcases Nat.even_or_odd j with hj | ⟨k, hk⟩
    · rwa [h.mul_pow, involution_even_power hc hj, one_mul] at hp
    · rw [hk, odd_power_of_commuting_marks hc h] at hp
      apply (hout (2 * k + 1) ?_).elim
      calc
        g ^ (2 * k + 1) = (g ^ (2 * k + 1) * c) * c := by rw [mul_assoc, hc, mul_one]
        _ = c := by rw [hp, one_mul]
  · intro hg
    have hj : Even j := he.trans_dvd (orderOf_dvd_of_pow_eq_one hg)
    rw [h.mul_pow, involution_even_power hc hj, hg, mul_one]

/-- A two-sided iteration keeps the Frobenius and the fixed conjugation
on their respective sides even when they do not commute. -/
theorem two_sided_iterate (g c τ : J) (j : ℕ) :
    ((fun x : J => g * x * c)^[j]) τ = g ^ j * τ * c ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ' g, pow_succ c]
    simp only [mul_assoc]

/-- The right-hand mark interchanges the two induced places whenever the
Frobenius fixes the coefficient place. -/
theorem place_after_two_sided_step {P : Type*} [MulAction J P]
    {c g τ : J} {w : P} (hc : c * c = 1) (hg : g • w = w) (j : ℕ) :
    (g ^ j * τ * c)⁻¹ • w = c • (τ⁻¹ • w) := by
  have hc' : c⁻¹ = c := by
    calc
      c⁻¹ = c⁻¹ * (c * c) := by rw [hc, mul_one]
      _ = c := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hpow : g ^ j • w = w := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, ih, hg]
  have hpow' : (g ^ j)⁻¹ • w = w := inv_smul_eq_iff.mpr hpow.symm
  rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hpow', hc']

end Group

private abbrev S3 := Equiv.Perm (Fin 3)

/-- Cubing the product of the marks does not yield an actual return at an
odd Frobenius depth. This holds for every odd depth. -/
theorem distinct_transpositions_no_return (k : ℕ) :
    (Equiv.swap (0 : Fin 3) 2 : S3) ^ (2 * k + 1) * Equiv.swap 0 1 ≠ 1 := by
  have hsq : (Equiv.swap (0 : Fin 3) 2 : S3) ^ 2 = 1 := by decide +kernel
  rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
  decide +kernel

#print axioms identity_fiber_return_iff
#print axioms identity_fiber_return_depths
#print axioms hits_high_weight_of_identity_fiber
#print axioms high_weight_return_iff
#print axioms high_weight_return_conjugate_frobenius_iff
#print axioms commute_of_identity_fiber_return
#print axioms commute_on_weight_fibers
#print axioms same_step_on_weight_fibers
#print axioms odd_power_of_commuting_marks
#print axioms orderOf_compound_at_split_return
#print axioms two_sided_iterate
#print axioms place_after_two_sided_step
#print axioms distinct_transpositions_no_return

end SuperZetaResearch.LiuComparison
