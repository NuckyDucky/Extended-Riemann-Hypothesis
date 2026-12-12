import MinimalCompositumFiniteCells
import DedekindFactorialRootCount
import DedekindIntegralGenerator

/-! Schur's polynomial-value argument, also present in Liu's `LargePrimeDivisors`,
produces arbitrarily late completely split primes in the cylinder. -/

namespace FieldTarget.MinimalCompositum

open NumberField Polynomial DyadicPrimeWindow PrimeHorn
open scoped Classical NumberField

noncomputable section

private theorem exists_eval_mul_ne_zero (f : ℤ[X]) (hf : f ≠ 0) (d : ℤ) (hd : d ≠ 0) :
    ∃ k : ℤ, f.eval (d * k) ≠ 0 := by
  by_contra! h
  apply hf
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ d * k)
    (mul_right_injective₀ hd) h

/-- Every nonconstant integer polynomial has a nonzero value divisible by a prime
beyond any cutoff. -/
theorem exists_prime_gt_dvd_eval (f : ℤ[X]) (hf : 0 < f.natDegree) (N : ℕ) :
    ∃ (p : ℕ) (t : ℤ), p.Prime ∧ N < p ∧ f.eval t ≠ 0 ∧ (p : ℤ) ∣ f.eval t := by
  let c := f.eval 0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  by_cases hc : c = 0
  · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
    obtain ⟨k, hk⟩ := exists_eval_mul_ne_zero f hf0 (p : ℤ) (by exact_mod_cast hp.ne_zero)
    have hdiv := Polynomial.sub_dvd_eval_sub ((p : ℤ) * k) 0 f
    change f.eval 0 = 0 at hc
    rw [hc, sub_zero, sub_zero] at hdiv
    exact ⟨p, (p : ℤ) * k, hp, by omega, hk,
      (dvd_mul_right (p : ℤ) k).trans hdiv⟩
  have hsub : f - C c ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, natDegree_C] at hf
    omega
  have hadd : f + C c ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, natDegree_neg, natDegree_C] at hf
    omega
  let g := f * (f - C c) * (f + C c)
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero hf0 hsub) hadd
  let d := c * (N.factorial : ℤ)
  have hd : d ≠ 0 := mul_ne_zero hc (by exact_mod_cast (Nat.factorial_pos N).ne')
  obtain ⟨k, hk⟩ := exists_eval_mul_ne_zero g hg d hd
  have hval0 : f.eval (d * k) ≠ 0 := by
    intro h
    exact hk (by simp [g, h])
  obtain ⟨a, ha⟩ := Polynomial.sub_dvd_eval_sub (d * k) 0 f
  let u := 1 + (N.factorial : ℤ) * (k * a)
  have hval : f.eval (d * k) = c * u := by
    dsimp only [d, u] at ha ⊢
    rw [sub_zero] at ha
    change f.eval (c * (N.factorial : ℤ) * k) - c = _ at ha
    linear_combination ha
  simp only [g, eval_mul, eval_sub, eval_add, eval_C, hval] at hk
  have hu : u.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · exact hk (by rw [h]; ring)
    · exact hk (by rw [h]; ring)
  let p := u.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime hu
  have hpU : (p : ℤ) ∣ u := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd _)
  refine ⟨p, d * k, hp, ?_, hval0, hval.symm ▸ dvd_mul_of_dvd_right hpU c⟩
  by_contra! hsmall
  have hpF : (p : ℤ) ∣ (N.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hsmall)
  have hp1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_mul_of_dvd_left hpF (k * a))).mp hpU
  exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast hp1))

/-- At an unramified prime of a Galois field, a single residue root forces complete splitting. -/
theorem exists_split_prime_gt (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ ¬ (p : ℤ) ∣ discr K ∧
      rationalPrimeSplitsCompletely K p := by
  obtain ⟨θ, hθ⟩ := exists_integral_element_exponent_pos K
  obtain ⟨p, t, hp, hlarge, _, hval⟩ := exists_prime_gt_dvd_eval (minpoly ℤ θ)
    (minpoly.natDegree_pos θ.isIntegral) (M + RingOfIntegers.exponent θ + (discr K).natAbs)
  have hindex : ¬ p ∣ RingOfIntegers.exponent θ := by
    intro hd
    have := Nat.le_of_dvd hθ hd
    omega
  have hdisc : ¬ (p : ℤ) ∣ discr K := by
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) (Int.natCast_dvd.mp hd)
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hroot : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot (t : ZMod p) := by
    rw [IsRoot.def, eval_intCast_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hval
  have hpos : 0 < residueDegreeMass K p 1 := by
    rw [residueDegreeMass_one_eq_minpoly_roots K θ hindex, Finset.card_pos]
    refine ⟨(t : ZMod p), Multiset.mem_toFinset.mpr ?_⟩
    exact (mem_roots ((minpoly.monic θ.isIntegral).map _).ne_zero).mpr hroot
  rw [residueDegreeMass_one_eq_splitDegree K hp hdisc] at hpos
  exact ⟨p, by omega, hp, hdisc, by by_contra hs; simp [hs] at hpos⟩

/-- At every cutoff there is a later completely split prime in its own dyadic cell,
with the original sextic coefficient and the exact relative log score. -/
theorem exists_upper_split_cylinder_prime_gt (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p ∈ cellIndices p ∧
      p % 12 = 1 ∧ rationalPrimeSplitsCompletely Upper p ∧
      (∀ P : PlaceChoices, signedPrimeCoefficient P p = -2) ∧
      relativeGoodPrimeScore CommutatorField Upper p = -16 * Real.log p := by
  obtain ⟨p, hlarge, hp, _, hs⟩ := exists_split_prime_gt Upper (max M 46)
  have hcell : p ∈ cellIndices p := by
    have := hp.pos
    simp [cellIndices, show p < 2 * p by omega]
  have hgood := relativeGoodPrime_of_mem_cell_of_ge_46
    (le_of_lt ((le_max_right M 46).trans_lt hlarge)) hcell hp
  have hmod : p % 12 = 1 := by
    by_contra hm
    exact (nonsplit_off_mod_twelve hgood hm).2 hs
  have hdown := rationalPrimeSplitsCompletely_of_tower CommutatorField Upper hp
    hgood.2.1 hgood.2.2 hs
  have hdegree : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  have hscore : relativeGoodPrimeScore CommutatorField Upper p = -16 * Real.log p := by
    rw [relativeGoodPrimeScore, ite_eq_left hgood,
      relativeDedekindPrimeScore_of_splitTower CommutatorField Upper hp hgood.2.1 hgood.2.2,
      ite_eq_left hdown, ite_eq_left hs, hdegree, upper_finrank]
    norm_num
  refine ⟨p, (le_max_left M 46).trans_lt hlarge, hp, hcell, hmod, hs, ?_, hscore⟩
  intro P
  have heq := (relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient P hp hmod).symm.trans hscore
  have hlog : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have h := mul_right_cancel₀ hlog heq
  linarith only [h]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.exists_prime_gt_dvd_eval
#print axioms FieldTarget.MinimalCompositum.exists_split_prime_gt
#print axioms FieldTarget.MinimalCompositum.exists_upper_split_cylinder_prime_gt
