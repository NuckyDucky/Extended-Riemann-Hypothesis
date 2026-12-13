import StepFiveChannels
import DedekindDiscriminant23NormForms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The quadratic term of the split-prime score is a rational Dirichlet
prime sum at modulus 23. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget IsDedekindDomain NumberField DyadicPrimeWindow
open scoped NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local instance (priority := 5000) modEq (n : ℕ) : DecidableEq (ZMod n) := ZMod.decidableEq n
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩

/-- The integral generator gives residue degree one precisely when its
polynomial has a root in the rational residue field. -/
theorem quadratic_inertiaDegIn_eq_one_iff_residue_root {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) = 1 ↔
      ∃ r : ZMod p, r ^ 2 - r + 6 = 0 := by
  classical
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let P := cutoffRationalPrime hp
  let : P.asIdeal.IsMaximal := P.isMaximal
  have hNorm : P.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  change P.asIdeal.inertiaDegIn (𝓞 F23) = 1 ↔ _
  constructor
  · intro hd
    obtain ⟨Q⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 F23)))
    let q := Q.val
    let : q.IsPrime := Q.property.1
    let : q.LiesOver P.asIdeal := Q.property.2
    have hdeg : q.inertiaDeg (𝓞 ℚ) = 1 :=
      (Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)).symm.trans hd
    have hqNorm : q.absNorm = p := by
      simpa only [hNorm, hdeg, pow_one] using (Ideal.absNorm_pow_inertiaDeg P.asIdeal q).symm
    let R := (𝓞 F23) ⧸ q
    have hcard : Nat.card R = p := by
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hqNorm
    let : Finite R := Nat.finite_of_card_ne_zero (hcard.trans_ne hp.ne_zero)
    let : Fintype R := Fintype.ofFinite R
    let e : ZMod p ≃+* R := ZMod.ringEquivOfPrime R hp (by
      simpa only [Nat.card_eq_fintype_card] using hcard)
    let f := e.symm.toRingHom.comp (Ideal.Quotient.mk q)
    refine ⟨f discriminant23Omega, ?_⟩
    have hpoly : discriminant23Omega ^ 2 - discriminant23Omega + 6 = 0 := by
      linear_combination discriminant23Omega_sq
    calc
      _ = f (discriminant23Omega ^ 2 - discriminant23Omega + 6) := by
        rw [map_add, map_sub, map_pow, map_ofNat]
      _ = f 0 := congrArg (fun x : 𝓞 F23 => f x) hpoly
      _ = 0 := map_zero f
  · rintro ⟨r, hr⟩
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let q := discriminant23ResidueIdeal p r hr
    let hPrime : q.IsPrime := discriminant23ResidueIdeal_isPrime r hr
    let : q.IsPrime := hPrime
    have hqNorm : q.absNorm = p := discriminant23ResidueIdeal_absNorm r hr
    let : q.LiesOver P.asIdeal := ⟨P.isMaximal.eq_of_le (Ideal.comap_ne_top _ hPrime.ne_top) (by
      change Ideal.span {(p : 𝓞 ℚ)} ≤ q.comap (algebraMap (𝓞 ℚ) (𝓞 F23))
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      simpa only [hqNorm] using Ideal.absNorm_mem q)⟩
    have h := Ideal.absNorm_pow_inertiaDeg P.asIdeal q
    rw [hNorm, hqNorm] at h
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)]
    exact Nat.pow_right_injective hp.one_lt (h.trans (pow_one p).symm)

private theorem legendreSym_neg_twenty_three {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p := by
  have hp : p.Prime := Fact.out
  have hRec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) h2
  simp only [Nat.cast_ofNat] at hRec
  rw [legendreSym.at_neg h2, hRec, ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr h2)]
  norm_num only [show 23 / 2 = 11 by decide, pow_mul, show (-1 : ℤ) ^ 11 = -1 by decide]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- At unramified rational primes the degree-one test is the square test
modulo 23. The prime 2 is included. -/
theorem quadratic_inertiaDegIn_eq_one_iff_square_mod23 {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) = 1 ↔ IsSquare (p : ZMod 23) := by
  rw [quadratic_inertiaDegIn_eq_one_iff_residue_root hp]
  by_cases h2 : p = 2
  · subst p
    exact iff_of_true ⟨0, by decide +kernel⟩ ⟨5, by decide +kernel⟩
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 h2
  have hN : ((-23 : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, neg_ne_zero, Nat.cast_ofNat] using
      ZMod.prime_ne_zero p 23 h23
  have hP : ((p : ℤ) : ZMod 23) ≠ 0 := by
    simpa only [Int.cast_natCast] using ZMod.prime_ne_zero 23 p h23.symm
  rw [← Int.cast_natCast p, ← (legendreSym.eq_one_iff 23 hP),
    ← legendreSym_neg_twenty_three h2, legendreSym.eq_one_iff p hN]
  push_cast
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨2 * r - 1, ?_⟩
    change -(23 : ZMod p) = (2 * r - 1) * (2 * r - 1)
    calc
      _ = 4 * (r ^ 2 - r + 6) - 23 := by rw [hr, mul_zero, zero_sub]
      _ = _ := by ring
  · rintro ⟨r, hr⟩
    refine ⟨(1 + r) / 2, ?_⟩
    field_simp [htwo]
    linear_combination -hr

/-- The quadratic Dirichlet character of the base field. -/
def quadraticCharacter23 : DirichletCharacter ℂ 23 :=
  (quadraticChar (ZMod 23)).ringHomComp (Int.castRingHom ℂ)

theorem quadraticCharacter23_ne_one : quadraticCharacter23 ≠ 1 := by
  intro h
  have h' := (MulChar.ringHomComp_eq_one_iff
    (f := Int.castRingHom ℂ) Int.cast_injective).mp h
  exact quadraticChar_ne_one (by norm_num [ZMod.ringChar_zmod_n]) h'

#print axioms SuperZetaResearch.Discriminant23SplitMass.quadratic_inertiaDegIn_eq_one_iff_residue_root
#print axioms SuperZetaResearch.Discriminant23SplitMass.quadratic_inertiaDegIn_eq_one_iff_square_mod23
#print axioms SuperZetaResearch.Discriminant23SplitMass.quadraticCharacter23_ne_one

end
end SuperZetaResearch.Discriminant23SplitMass
